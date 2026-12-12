import SignedDescent

/-! Transfer local modular identities to the previously checked signed path.
No assumption about the signs, divisibility or sizes of internal residues
other than the split identities. -/
namespace ScaledDescent
open SignedDescent

def liftScore (q cap z : Int) := if z ≤ cap then z else cap - q

theorem lift_le {q cap : Int} (hq : 0 < q) (z : Int) :
    liftScore q cap z ≤ cap := by
  unfold liftScore
  split <;> omega

/-- Additivity mod q alone suffices. The cap can be asymmetric. -/
theorem split {q a b l r : Int}
    (hq : 0 < q) (bound : a + b < q) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    liftScore q a l + liftScore q b r ≤ liftScore q (a+b) ((l+r) % q) := by
  by_cases h : l ≤ a ∧ r ≤ b
  · have hs := Int.emod_eq_of_lt (show 0 ≤ l+r by omega) (show l+r < q by omega)
    rw [hs]
    simp [liftScore,h.1,h.2,show l+r ≤ a+b by omega]
  · have hp := Int.emod_nonneg (l+r) (show q ≠ 0 by omega)
    unfold liftScore
    split <;> split <;> split <;> omega

def encode (q : Int) (cap raw : Score) : Score :=
  fun u => liftScore q (cap u) (raw u)

structure Tree (q : Int) (n : Nat) (cap raw : Score) : Prop where
  positive : 0 < q
  room : ∀ u : Bits, u.length ≤ n → cap u < q
  nonneg : ∀ u : Bits, u.length ≤ n → 0 ≤ raw u
  budget : ∀ u : Bits, u.length < n → cap u = cap (u ++ [false]) + cap (u ++ [true])
  add : ∀ u : Bits, u.length < n →
    raw u = (raw (u ++ [false]) + raw (u ++ [true])) % q

theorem path {q n cap raw} (h : Tree q n cap raw) (u xs : Bits)
    (d : Int) (hlen : u.length + xs.length = n) :
    Along (encode q cap raw) u d xs := by
  induction xs generalizing u d with
  | nil => exact True.intro
  | cons x xs ih =>
    simp only [List.length_cons] at hlen
    have hu : u.length < n := by omega
    have hb := h.room u (by omega)
    rw [h.budget u hu] at hb
    refine ⟨?_, ih _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)⟩
    simp only [encode]
    rw [h.budget u hu,h.add u hu]
    exact split h.positive hb
      (h.nonneg _ (by simp; omega)) (h.nonneg _ (by simp; omega))

theorem visit_length (s : Score) (u xs : Bits) (d : Int) :
    (visit s u d xs).length = u.length + xs.length := by
  induction xs generalizing u d with
  | nil => simp [visit]
  | cons x xs ih => simp [visit,ih]; omega

/-- If the closed residue vanishes then a positive terminal residue is
impossible. The only leaf bounds used are for the selected leaf and x. -/
theorem refute {q n cap raw} (h : Tree q n cap raw)
    (x : Bits) (len : x.length = n)
    (root : raw [] = 0)
    (leaf : ∀ y : Bits, y.length = n → raw y ≤ cap y) :
    raw x = 0 := by
  have small (y : Bits) (hy : y.length = n) : encode q cap raw y = raw y := by
    simp [encode,liftScore,leaf y hy]
  let s := encode q cap raw
  have hroot : s [] < 1 := by
    simp only [s,encode,liftScore,root]
    have := h.positive
    split <;> omega
  have hy : (visit s [] 1 x).length = n := by simp [visit_length,len]
  have hv : 0 ≤ s (visit s [] 1 x) := by
    change 0 ≤ encode q cap raw _
    rw [small _ hy]
    exact h.nonneg _ (by omega)
  have hp := (descend s [] 1 x hroot (path h [] x 1 (by simp [len])) hv).2
  change encode q cap raw ([] ++ x) < 1 at hp
  rw [List.nil_append,small x len] at hp
  have := h.nonneg x (by omega)
  omega

end ScaledDescent

namespace ScaledDescent

/-- x represents s times y with error divisible by s*q. -/
def Represents (q s y x : Int) : Prop := ∃ e : Int, x = s * (y + q*e)

theorem combine {q s t y z x w : Int} (a : Represents q s y x)
    (b : Represents q t z w) : Represents q (s*t) (y*z) (x*w) := by
  obtain ⟨e,rfl⟩ := a
  obtain ⟨f,rfl⟩ := b
  refine ⟨y*f + e*(z + q*f), ?_⟩
  have k : (y + q*e)*(z + q*f) = y*z + q*(y*f + e*(z + q*f)) := by
    rw [Int.add_mul, Int.mul_add y, Int.mul_add q (y*f), ← Int.add_assoc]
    ac_rfl
  rw [← k]
  ac_rfl

/-- For a reconstruction coefficient a/d, the child precision is q*d.
The scheduled parent scale is u*d*s, where s already includes all sibling
scales. There is no division of a live residue. -/
theorem discharge {q d s x y : Int} (u a : Int)
    (h : Represents (q*d) s y x) :
    (u*d*s)*q ∣ (u*a)*x - (u*a)*s*y := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨a*e, ?_⟩
  rw [← Int.mul_assoc,Int.mul_add]
  have k : u*a*s*(q*d*e) = u*d*s*q*(a*e) := by ac_rfl
  rw [k]
  omega

theorem accumulate {ι : Type} (Q : Int) (l : List ι) (f g : ι → Int)
    (h : ∀ i ∈ l, Q ∣ f i - g i) :
    Q ∣ (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    rw [show f i + (l.map f).sum - (g i + (l.map g).sum) =
        f i - g i + ((l.map f).sum - (l.map g).sum) by omega]
    exact Int.dvd_add a b

end ScaledDescent

namespace ScaledDescent

/-- An input to a scaled product. The scale is multiplied once per sibling. -/
structure Contribution where
  scale : Int
  exactValue : Int
  raw : Int

def prodOf (l : List Contribution) (f : Contribution → Int) : Int :=
  (l.map f).prod

theorem product_rep (q : Int) (l : List Contribution)
    (h : ∀ x ∈ l, Represents q x.scale x.exactValue x.raw) :
    Represents q (prodOf l (·.scale)) (prodOf l (·.exactValue)) (prodOf l (·.raw)) := by
  induction l with
  | nil =>
    refine ⟨0, ?_⟩
    simp [prodOf]
  | cons x xs ih =>
    exact combine (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))

/-- a is the integral numerator of an interpolation weight with
denominator d. u is the additional scale needed to align that term. -/
structure Row where
  d : Int
  u : Int
  a : Int
  children : List Contribution

def Row.value (r : Row) := r.u * r.a * prodOf r.children (·.raw)
def Row.ideal (r : Row) :=
  r.u * r.a * prodOf r.children (·.scale) * prodOf r.children (·.exactValue)

def Row.good (q s : Int) (r : Row) : Prop :=
  s = r.u*r.d*prodOf r.children (·.scale) ∧
    ∀ x ∈ r.children, Represents (q*r.d) x.scale x.exactValue x.raw

/-- Assemble all the integer rows of one output coefficient. It remains
the caller's job to prove ideal recovery at the given input. The terms
may include signed coefficients and scale factors for jet coordinates. -/
theorem recover (q s target : Int) (rs : List Row)
    (goods : ∀ r ∈ rs, Row.good q s r)
    (ideal : s*q ∣ (rs.map Row.ideal).sum - s*target) :
    Represents q s target (rs.map Row.value).sum := by
  have aux (r : Row) (hr : r ∈ rs) : s*q ∣ r.value - r.ideal := by
    obtain ⟨align, kids⟩ := goods r hr
    rw [align]
    exact discharge r.u r.a (product_rep (q*r.d) r.children kids)
  have all := Int.dvd_add (accumulate (s*q) rs Row.value Row.ideal aux) ideal
  obtain ⟨k,hk⟩ := all
  refine ⟨k,?_⟩
  rw [Int.mul_add,← Int.mul_assoc]
  omega

end ScaledDescent
#print axioms ScaledDescent.refute
#print axioms ScaledDescent.recover

namespace ScaledDescent

/-! To establish the contraction identity with one side pinned, consider
the difference from the proposed product. Split one free table into two
restrictions at a time. Work modulo the call's precision. No need to divide
a non-unit or replay the proof for both children. -/

variable {α : Type} [Zero α] [Add α] [DecidableEq α]

def follow (dif : SignedDescent.Bits → α) (u : SignedDescent.Bits) :
    Nat → SignedDescent.Bits
  | 0 => u
  | n+1 => follow dif (u ++ [decide (dif (u ++ [false]) = 0)]) n

theorem pin (dif : SignedDescent.Bits → α) (zero : (0 : α) + 0 = 0)
    (n : Nat) (u : SignedDescent.Bits) (m : Nat) (h : u.length + m = n)
    (law : ∀ v : SignedDescent.Bits, v.length < n →
      dif v = dif (v ++ [false]) + dif (v ++ [true]))
    (last : dif (follow dif u m) = 0) : dif u = 0 := by
  induction m generalizing u with
  | zero => exact last
  | succ m ih =>
    let b := decide (dif (u ++ [false]) = 0)
    have low := ih (u ++ [b]) (by simp [List.length_append]; omega) last
    rw [law u (by omega)]
    by_cases hl : dif (u ++ [false]) = 0
    · simp only [b,decide_eq_true hl] at low
      rw [hl,low,zero]
    · simp only [b,decide_eq_false hl] at low
      exact False.elim (hl low)

end ScaledDescent
#print axioms ScaledDescent.pin
