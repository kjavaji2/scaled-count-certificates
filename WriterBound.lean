import ScaledDescent

/-! Symbolic descent and a finite cost bound. Local budgets are explicit
parameters. In particular the IPS-to-EF simulation is never an axiom. -/
namespace WriterBound
open SignedDescent

/-- At a child use cutoff h. An oversized child is followed first.
Otherwise take the challenge bit. -/
def pick (h l r : Nat) (x : Bool) :=
  if h ≤ l then false else if h ≤ r then true else x

/-- All assumptions are local to the selected wires. No sign invariant. -/
theorem step (q h p l r : Nat) (ag x : Bool) (space : 2*h ≤ q)
    (split : p = (l+r)%q)
    (inv : 2*h ≤ p ∨ (p = 0 ∧ ag = true)) :
    let y := pick h l r x
    let v := if y then r else l
    h ≤ v ∨ (v = 0 ∧ ag = true ∧ y = x) := by
  by_cases hl : h ≤ l
  · simp [pick,hl]
  by_cases hr : h ≤ r
  · simp [pick,hl,hr]
  rw [Nat.mod_eq_of_lt (show l+r < q by omega)] at split
  have z : l = 0 ∧ r = 0 ∧ ag = true := by
    rcases inv with gt|eq
    · omega
    · exact ⟨by omega,by omega,eq.2⟩
  have yy : pick h l r x = x := by simp [pick,hl,hr]
  simp only [yy]
  simp [z.1,z.2.1,z.2.2]

/-- The previous selection function suffices with split identities for
the visited prefixes only. This models the proof writer's actual queries. -/
inductive Queries {α : Type} [Zero α] [Add α] [DecidableEq α]
    (d : Bits → α) : Bits → Nat → Prop where
  | stop (u : Bits) : Queries d u 0
  | next {u : Bits} {n : Nat} (split : d u = d (u++[false]) + d (u++[true]))
      (tail : Queries d (u++[decide (d (u++[false]) = 0)]) n) :
      Queries d u (n+1)

theorem useOnce {α : Type} [Zero α] [Add α] [DecidableEq α]
    (d : Bits → α) (zero : (0:α) + 0 = 0)
    (u : Bits) (m : Nat) (seen : Queries d u m)
    (terminal : d (ScaledDescent.follow d u m) = 0) : d u = 0 := by
  induction seen with
  | stop => exact terminal
  | @next u n split tail ih =>
    rw [ScaledDescent.follow] at terminal
    have sel := ih terminal
    rw [split]
    by_cases h : d (u++[false]) = 0
    · simp [h] at sel
      rw [h,sel,zero]
    · simp [h] at sel

/-- There are n distinct child occurrences even if descriptions coincide. -/
inductive Call where
  | node (n : Nat) (child : Fin n → Call)

def total {n : Nat} (f : Fin n → Nat) := ((List.finRange n).map f).sum

theorem totalBound {n b : Nat} (f : Fin n → Nat) (h : ∀ i, f i ≤ b) :
    total f ≤ n*b := by
  have aux (xs : List (Fin n)) : (xs.map f).sum ≤ xs.length*b := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := h a
      omega
  simpa [total] using aux (List.finRange n)

/-- f is the fixed branch allowance, k the geometrically decreasing
allowance. d covers remaining depth. A leaf may stop early. -/
def Fits (f : Nat) : Call → Nat → Nat → Prop
  | .node n c, d, k =>
      n ≤ 2^(f+k) ∧ ∀ i, d > 0 ∧ Fits f (c i) (d-1) (k/2)

/-- The emitted stream in additive units. A caller can use a single
upper bound for all local work at each node. -/
def emit (localCost : Call → Nat) : Call → Nat
  | .node n c => localCost (.node n c) + total (fun i => emit localCost (c i))

def expo (f d k : Nat) := (f+1)*d + 2*k

theorem charge (f b : Nat) (cost : Call → Nat) (bound : ∀ t, cost t ≤ b)
    (t : Call) (d k : Nat) (ok : Fits f t d k) :
    emit cost t ≤ 2^(expo f d k)*b := by
  induction t generalizing d k with
  | node n c ih =>
    rw [emit]
    rw [Fits] at ok
    cases d with
    | zero =>
      have hn : n = 0 := by
        apply Classical.byContradiction
        intro ne
        have := (ok.2 ⟨0, Nat.pos_of_ne_zero ne⟩).1
        omega
      subst n
      simp only [total, List.finRange_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      exact Nat.le_trans (bound _) (Nat.le_mul_of_pos_left b (Nat.two_pow_pos _))
    | succ d =>
      let e := expo f d (k/2)
      have each (i : Fin n) : emit cost (c i) ≤ 2^e*b :=
        ih i d (k/2) (ok.2 i).2
      have hi := totalBound _ each
      have hn : n * (2^e*b) ≤ 2^(f+k+e)*b := by
        rw [Nat.pow_add, Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ok.1
      have he : f+k+e+1 ≤ expo f (d+1) k := by
        unfold e expo
        rw [Nat.mul_succ]
        omega
      have hp := Nat.mul_le_mul_right b
        (Nat.pow_le_pow_right (show 0 < 2 by decide) he)
      rw [Nat.pow_succ, Nat.mul_right_comm] at hp
      have hb := Nat.le_mul_of_pos_left b (Nat.two_pow_pos (f+k+e))
      have hl := bound (.node n c)
      omega

/-- Every occurrence is allowed A units of work plus A replays of
the *entire* raw computation. Replays do not contain derivations. -/
theorem writer (f d k a : Nat) (t : Call) (ok : Fits f t d k)
    (raw localWork replays : Call → Nat)
    (bounds : ∀ v, raw v ≤ 2^a ∧ localWork v ≤ 2^a ∧ replays v ≤ 2^a) :
    emit (fun v => localWork v + replays v * emit raw t) t
       ≤ 2^(2*(expo f d k+a)+1) := by
  have rb : emit raw t ≤ 2^(expo f d k+a) := by
    rw [Nat.pow_add]
    exact charge f (2^a) raw (fun v => (bounds v).1) t d k ok
  have loc (v : Call) :
      localWork v + replays v * emit raw t ≤ 2^(a+(expo f d k+a)+1) := by
    rw [Nat.pow_succ, Nat.pow_add 2 a]
    have hm := Nat.mul_le_mul (bounds v).2.2 rb
    have hh := Nat.le_mul_of_pos_right (2^a) (Nat.two_pow_pos (expo f d k+a))
    have := (bounds v).2.1
    omega
  have h := charge f _ _ loc t d k ok
  rw [← Nat.pow_add, show expo f d k + (a+(expo f d k+a)+1) =
      2*(expo f d k+a)+1 by omega] at h
  exact h

/-- Multiplication of the scales on up to 64 siblings contributes
addition of their exponents. Taking a maximum across alternative
terms does not multiply this bound by their count. -/
def budget (loss : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => loss + 64 * budget loss d

theorem scale (loss d n δ : Nat) (hn : n ≤ 64) (hd : δ ≤ loss)
    (child : Fin n → Nat) (hs : ∀ i, child i ≤ budget loss d) :
    δ + total child ≤ budget loss (d+1) := by
  rw [budget]
  exact Nat.add_le_add hd
    (Nat.le_trans (totalBound child hs) (Nat.mul_le_mul_right _ hn))

theorem polynomialWidth (loss d : Nat) : budget loss d ≤ loss * 65^d := by
  induction d with
  | zero => simp [budget]
  | succ d ih =>
    rw [budget, Nat.pow_succ, ← Nat.mul_assoc]
    have := Nat.le_mul_of_pos_right loss (Nat.pow_pos (show 0 < 65 by decide) (n:=d))
    omega

end WriterBound
#print axioms WriterBound.step
#print axioms WriterBound.useOnce
#print axioms WriterBound.writer
#print axioms WriterBound.scale
#print axioms WriterBound.polynomialWidth
