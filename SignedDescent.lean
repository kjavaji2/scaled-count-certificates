import Std

/-! One path suffices to certify a pointwise upper bound. All arithmetic is
over integers. No global assumption of nonnegative internal scores.
The score can differ for different challenges. -/
namespace SignedDescent

abbrev Bits := List Bool
abbrev Score := Bits → Int

def pay (d : Int) (x y : Bool) : Int := if y = x then d else 0

def choose (s : Score) (u : Bits) (d : Int) (x : Bool) : Bool :=
  decide (pay d x false ≤ s (u ++ [false]))

def visit (s : Score) (u : Bits) (d : Int) : Bits → Bits
  | [] => u
  | x :: xs =>
    let y := choose s u d x
    visit s (u ++ [y]) (pay d x y) xs

def Along (s : Score) (u : Bits) (d : Int) : Bits → Prop
  | [] => True
  | x :: xs =>
    let y := choose s u d x
    s (u ++ [false]) + s (u ++ [true]) ≤ s u ∧
      Along s (u ++ [y]) (pay d x y) xs

theorem step (s : Score) (u : Bits) (d : Int) (x : Bool)
    (h : s u < d) (hadd : s (u ++ [false]) + s (u ++ [true]) ≤ s u) :
    s (u ++ [choose s u d x]) < pay d x (choose s u d x) := by
  by_cases a : pay d x false ≤ s (u ++ [false])
  · simp only [choose,decide_eq_true a]
    cases x <;> simp [pay] at a ⊢ <;> omega
  · simp only [choose,decide_eq_false a]
    omega

/-- For a nonnegative final value, the chosen path had to stay on the
challenged input, and that input falls below its initial credit. -/
theorem descend (s : Score) (u : Bits) (d : Int) (xs : Bits)
    (h : s u < d) (ha : Along s u d xs)
    (hn : 0 ≤ s (visit s u d xs)) :
    visit s u d xs = u ++ xs ∧ s (u ++ xs) < d := by
  induction xs generalizing u d with
  | nil => simp [visit,h]
  | cons x xs ih =>
    let y := choose s u d x
    change s (u ++ [false]) + s (u ++ [true]) ≤ s u ∧
      Along s (u ++ [y]) (pay d x y) xs at ha
    change 0 ≤ s (visit s (u ++ [y]) (pay d x y) xs) at hn
    have hh := ih (u ++ [y]) (pay d x y) (step s u d x h ha.1) ha.2 hn
    rw [hh.1] at hn
    have eq : y = x := by
      apply Decidable.byContradiction
      intro ne
      have nz := hh.2
      simp only [pay,ne,↓reduceIte] at nz
      omega
    change visit s (u ++ [y]) (pay d x y) xs = _ ∧ _
    rw [hh.1]
    have h2 := hh.2
    simp [eq,pay] at h2 ⊢
    exact h2

/-- A pointwise implication, directly usable under a proposed satisfying input. -/
theorem excludes (s : Score) (x : Bits) (accept : Bits → Prop)
    (hroot : s [] ≤ 0) (ha : Along s [] 1 x)
    (hn : 0 ≤ s (visit s [] 1 x)) (hp : accept x → 1 ≤ s x) : ¬ accept x := by
  have hl := (descend s [] 1 x (by omega) ha hn).2
  simp only [List.nil_append] at hl
  intro hx
  have := hp hx
  omega

/-- At a given split a product has one active factor. Its other tables
are unchanged. The active index and the grouping may vary by term. -/
def FixedAt (u : Bits) (f : Score) : Prop :=
  ∀ b : Bool, f (u ++ [b]) = f u

def SplitAt (u : Bits) (f : Score) : Prop :=
  f (u ++ [false]) + f (u ++ [true]) = f u

def OneActive (u : Bits) (fs : List Score) : Prop :=
  ∃ pre post f, fs = pre ++ f :: post ∧ SplitAt u f ∧
    (∀ g ∈ pre, FixedAt u g) ∧ (∀ g ∈ post, FixedAt u g)

def product (fs : List Score) (u : Bits) : Int := (fs.map (· u)).prod

theorem fixedProduct {u : Bits} {fs : List Score} (h : ∀ f ∈ fs, FixedAt u f) :
    FixedAt u (product fs) := by
  intro b
  unfold product
  exact congrArg List.prod (List.map_congr_left (fun f hf => h f hf b))

theorem splitProduct {u : Bits} {fs : List Score} (h : OneActive u fs) :
    SplitAt u (product fs) := by
  obtain ⟨pre,post,f,rfl,ha,hp,hq⟩ := h
  have fact (v : Bits) :
      product (pre ++ f :: post) v = product pre v * (f v * product post v) := by
    simp [product,List.prod_append]
  unfold SplitAt at *
  rw [fact,fact,fact,fixedProduct hp,fixedProduct hp,fixedProduct hq,fixedProduct hq,
    ← Int.mul_add, ← Int.add_mul,ha]

abbrev Term := Int × List Score
def total (ts : List Term) (u : Bits) : Int :=
  (ts.map (fun t => t.1 * product t.2 u)).sum

theorem splitSum {u : Bits} {ts : List Term} (h : ∀ t ∈ ts, OneActive u t.2) :
    SplitAt u (total ts) := by
  induction ts with
  | nil => simp [SplitAt,total]
  | cons t ts ih =>
    have hp := splitProduct (h t (by simp))
    have ht := ih (fun z hz => h z (by simp [hz]))
    unfold SplitAt at *
    simp only [total,List.map_cons,List.sum_cons] at ht ⊢
    have hw := congrArg (fun z => t.1 * z) hp
    simp only [Int.mul_add] at hw
    omega

theorem steps {ts : List Term} {n : Nat}
    (layout : ∀ u : Bits, u.length < n → ∀ t ∈ ts, OneActive u t.2)
    (u xs : Bits) (d : Int) (hlen : u.length + xs.length = n) :
    Along (total ts) u d xs := by
  induction xs generalizing u d with
  | nil => exact True.intro
  | cons x xs ih =>
    simp only [List.length_cons] at hlen
    exact ⟨Int.le_of_eq (splitSum (layout u (by omega))),
      ih _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)⟩

/-- The conditional rows of the tables are supplied by the caller.
No positivity is required of any summand or any internal total. -/
theorem signedExclusion (ts : List Term) (x : Bits) (accept : Bits → Prop)
    (layout : ∀ u : Bits, u.length < x.length → ∀ t ∈ ts, OneActive u t.2)
    (hroot : total ts [] ≤ 0)
    (hn : 0 ≤ total ts (visit (total ts) [] 1 x))
    (hp : accept x → 1 ≤ total ts x) : ¬ accept x :=
  excludes _ _ _ hroot (steps layout [] x 1 (by simp)) hn hp

end SignedDescent

#print axioms SignedDescent.descend
#print axioms SignedDescent.signedExclusion
