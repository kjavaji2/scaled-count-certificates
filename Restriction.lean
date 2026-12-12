import WriterBound
namespace Restriction
open SignedDescent

/-- With c a power of two, this is a low-bit test and an unsigned bound. -/
def Good (c h r : Nat) := r % c = 0 ∧ r/c ≤ h

instance (c h r : Nat) : Decidable (Good c h r) := by unfold Good; infer_instance

theorem normalize {q c h p l r : Nat} (pos : 0 < c) (room : c*(2*h)<q)
    (split : p = (l+r)%q) (hl : Good c h l) (hr : Good c h r) :
    Good c (2*h) p ∧ p/c = l/c + r/c := by
  have sl : c*(l/c) = l := by
    have t := Nat.mod_add_div l c
    rw [hl.1,Nat.zero_add] at t
    exact t
  have sr : c*(r/c) = r := by
    have t := Nat.mod_add_div r c
    rw [hr.1,Nat.zero_add] at t
    exact t
  have b : l/c + r/c ≤ 2*h := by have := hl.2; have := hr.2; omega
  have ss : c*(l/c + r/c) = l+r := by rw [Nat.mul_add,sl,sr]
  have room' := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c b) room
  rw [ss] at room'
  rw [split,Nat.mod_eq_of_lt room',← ss]
  unfold Good
  rw [Nat.mul_mod_right,Nat.mul_div_cancel_left _ pos]
  exact ⟨⟨rfl,b⟩,rfl⟩

def chooseBad (c h l : Nat) := decide (Good c h l)

/-- Only the displayed split and the selected child's goodness are needed. -/
theorem back {q c h p l r : Nat} (pos : 0 < c) (room : c*(2*h)<q)
    (split : p = (l+r)%q)
    (sel : Good c h (if chooseBad c h l then r else l)) :
    Good c (2*h) p := by
  by_cases b : Good c h l
  · simp [chooseBad,b] at sel
    exact (normalize pos room split b sel).1
  · simp [chooseBad,b] at sel

def leaf (c : Nat) (v : Bool) := if v then c else 0

theorem atLeaf (c : Nat) (pos : 0 < c) (v : Bool) :
    Good c 1 (leaf c v) ∧ leaf c v / c = v.toNat := by
  cases v <;> simp [Good,leaf,Nat.div_self pos]

/-- A path of visited split equations. The single child at the next
level is chosen by testing the left word for a violation. -/
inductive Route (q c : Nat) (v : Bits → Nat) : Bits → Nat → Prop where
  | final {u : Bits} (w : Bool) (endEq : v u = leaf c w) : Route q c v u 0
  | more {u : Bits} {k : Nat}
      (split : v u = (v (u++[false]) + v (u++[true]))%q)
      (tail : Route q c v (u++[chooseBad c (2^k) (v (u++[false]))]) k) :
      Route q c v u (k+1)

theorem valid {q c : Nat} {v : Bits → Nat} {u : Bits} {k : Nat}
    (pos : 0 < c) (room : c*2^k < q) (seen : Route q c v u k) :
    Good c (2^k) (v u) := by
  induction seen with
  | final w e => rw [e,Nat.pow_zero]; exact (atLeaf c pos w).1
  | @more u k split _ ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2] at room ⊢
    have less := Nat.mul_le_mul_left c (show 2^k ≤ 2*2^k by omega)
    have sg := ih (Nat.lt_of_le_of_lt less room)
    apply back pos room split
    cases e : chooseBad c (2^k) (v (u++[false])) <;> simp [e] at sg ⊢ <;> exact sg

/-- Child paths imply the unscaled restriction identity at their parent. -/
theorem restrict {q c : Nat} {v : Bits → Nat} {u : Bits} {k : Nat}
    (pos : 0 < c) (room : c*2^(k+1)<q)
    (split : v u = (v (u++[false]) + v (u++[true]))%q)
    (l : Route q c v (u++[false]) k) (r : Route q c v (u++[true]) k) :
    v u / c = v (u++[false]) / c + v (u++[true]) / c := by
  rw [Nat.pow_succ,Nat.mul_comm (2^k) 2] at room
  have less := Nat.mul_le_mul_left c (show 2^k ≤ 2*2^k by omega)
  have space := Nat.lt_of_le_of_lt less room
  exact (normalize pos room split (valid pos space l) (valid pos space r)).2

/-- The tree of exact counts read off by dropping the low bits. -/
def path (mass : Bits → Nat) (u : Bits) (offset : Nat) : Bits → Nat
  | [] => offset + mass u
  | x::xs => path mass (u++[x]) (if x then offset + mass (u++[false]) else offset) xs

/-- Only the right spine is used to compute the last cumulative value. -/
inductive Spine (mass : Bits → Nat) : Bits → Nat → Prop where
  | done (u : Bits) : Spine mass u 0
  | next {u : Bits} {k : Nat}
      (eq : mass u = mass (u++[false]) + mass (u++[true]))
      (more : Spine mass (u++[true]) k) : Spine mass u (k+1)

theorem right (mass : Bits → Nat) (u : Bits) (b k : Nat) (ok : Spine mass u k) :
    path mass u b (List.replicate k true) = b + mass u := by
  induction ok generalizing b with
  | done => rfl
  | next eq more ih => rw [List.replicate_succ,path,ite_eq_left rfl,ih,eq,Nat.add_assoc]

theorem left (mass : Bits → Nat) (u : Bits) (b k : Nat) :
    path mass u b (List.replicate k false) = b + mass (u++List.replicate k false) := by
  induction k generalizing u with
  | zero => simp [path]
  | succ k ih => simp [List.replicate_succ,path,ih]

/-- After any common prefix u, consecutive words are 0 1^k and 1 0^k.
This gives the CLIP successor equation with the next leaf as increment. -/
theorem successor (mass : Bits → Nat) (u : Bits) (b k : Nat)
    (ok : Spine mass (u++[false]) k) :
    path mass u b (true::List.replicate k false) =
      path mass u b (false::List.replicate k true) +
      mass ((u++[true])++List.replicate k false) := by
  rw [path,path,ite_eq_left rfl,ite_eq_right (by decide),left,right _ _ _ _ ok]

end Restriction
#print axioms Restriction.normalize
#print axioms Restriction.back
#print axioms Restriction.atLeaf
#print axioms Restriction.right
#print axioms Restriction.left
#print axioms Restriction.successor
#print axioms Restriction.valid
#print axioms Restriction.restrict
