import KG83Katona

namespace Kneser3.KG83.Katona.Average

private theorem sum_const_on {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x = k) : totalWeight f xs = xs.length * k := by
  induction xs with
  | nil => simp [totalWeight]
  | cons x xs ih =>
    rw [totalWeight, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.succ_mul, Nat.add_comm]

private theorem sum_le_const_on {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) : totalWeight f xs ≤ xs.length * k := by
  induction xs with
  | nil => simp [totalWeight]
  | cons x xs ih =>
    simpa [totalWeight, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    totalWeight (fun x => f x + g x) xs = totalWeight f xs + totalWeight g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [totalWeight, ih, Nat.add_assoc, Nat.add_left_comm]

/-- A finite incidence table has the same total in either summation order. -/
theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (w : α → β → Nat) :
    totalWeight (fun x => totalWeight (w x) ys) xs =
      totalWeight (fun y => totalWeight (fun x => w x y) xs) ys := by
  induction xs with
  | nil =>
    simpa only [totalWeight, Nat.mul_zero] using
      (sum_const_on ys (fun _ => 0) 0 (fun _ _ => rfl)).symm
  | cons x xs ih =>
    change totalWeight (w x) ys + totalWeight (fun a => totalWeight (w a) ys) xs =
      totalWeight (fun y => w x y + totalWeight (fun a => w a y) xs) ys
    rw [ih, sum_add]

/-- Uniform column sums turn a common row total into an exact marginal identity.
The lists may count with multiplicity. -/
theorem uniform_marginal {C A : Type} (cycles : List C) (objs : List A)
    (w : C → A → Nat) (row marginal : Nat)
    (hrow : ∀ c ∈ cycles, totalWeight (w c) objs = row)
    (hcol : ∀ a ∈ objs, totalWeight (fun c => w c a) cycles = marginal) :
    objs.length * marginal = cycles.length * row := by
  calc
    objs.length * marginal =
        totalWeight (fun a => totalWeight (fun c => w c a) cycles) objs :=
      (sum_const_on objs _ marginal hcol).symm
    _ = totalWeight (fun c => totalWeight (w c) objs) cycles :=
      (sum_swap cycles objs w).symm
    _ = cycles.length * row := sum_const_on cycles _ row hrow

/-- Sum the row cap over the cycle list and count the chosen columns.
The column hypotheses apply directly to the chosen lists. -/
theorem family_weight_le {C A B : Type} (cycles : List C)
    (singles : List A) (pairs : List B)
    (ws : C → A → Nat) (wp : C → B → Nat)
    (ms mp cap : Nat)
    (hs : ∀ a ∈ singles, totalWeight (fun c => ws c a) cycles = ms)
    (hp : ∀ b ∈ pairs, totalWeight (fun c => wp c b) cycles = mp)
    (hcap : ∀ c ∈ cycles, totalWeight (ws c) singles + totalWeight (wp c) pairs ≤ cap) :
    singles.length * ms + pairs.length * mp ≤ cycles.length * cap := by
  calc
    singles.length * ms + pairs.length * mp =
        totalWeight (fun a => totalWeight (fun c => ws c a) cycles) singles +
        totalWeight (fun b => totalWeight (fun c => wp c b) cycles) pairs := by
      rw [sum_const_on singles _ ms hs, sum_const_on pairs _ mp hp]
    _ = totalWeight (fun c => totalWeight (ws c) singles + totalWeight (wp c) pairs)
          cycles := by
      rw [← sum_swap cycles singles ws, ← sum_swap cycles pairs wp, sum_add]
    _ ≤ cycles.length * cap := sum_le_const_on cycles _ cap hcap

/-- The arithmetic for a family partitioned into isolated triples and unordered
disjoint pairs. The positional lists supply the compatible sublists required by
the canonical check. The row-accounting premise identifies their weights with
the transported contributions from the chosen singleton and pair columns.

The row totals 32 and 320 count the positional objects of each kind. Uniformity
of the columns is the orbit double-counting input. -/
theorem almostIntersecting_size_le_21 {C A B V : Type}
    (cycles : List C) (allSingles : List A) (allPairs : List B)
    (singles : List A) (pairs : List B) (family : List V)
    (ws : C → A → Nat) (wp : C → B → Nat)
    (selected : C → List Object) (ms mp : Nat)
    (hcycles : cycles.length = 5040)
    (hallSingles : allSingles.length = 56) (hallPairs : allPairs.length = 280)
    (hsMem : ∀ a ∈ singles, a ∈ allSingles)
    (hpMem : ∀ b ∈ pairs, b ∈ allPairs)
    (hsize : family.length = singles.length + 2 * pairs.length)
    (hsRow : ∀ c ∈ cycles, totalWeight (ws c) allSingles = 8 * 4)
    (hpRow : ∀ c ∈ cycles, totalWeight (wp c) allPairs = 68 * 4 + 16 * 3)
    (hsUniform : ∀ a ∈ allSingles, totalWeight (fun c => ws c a) cycles = ms)
    (hpUniform : ∀ b ∈ allPairs, totalWeight (fun c => wp c b) cycles = mp)
    (hsub : ∀ c ∈ cycles, (selected c).Sublist objects)
    (hcompat : ∀ c ∈ cycles, (selected c).Pairwise (fun x y => compatible x y = true))
    (haccount : ∀ c ∈ cycles,
      totalWeight (ws c) singles + totalWeight (wp c) pairs =
        totalWeight weight (selected c)) :
    family.length ≤ 21 := by
  have hs := uniform_marginal cycles allSingles ws (8 * 4) ms hsRow hsUniform
  have hp := uniform_marginal cycles allPairs wp (68 * 4 + 16 * 3) mp hpRow hpUniform
  rw [hallSingles, hcycles] at hs
  rw [hallPairs, hcycles] at hp
  have hms : ms = 4 * 720 := by omega
  have hmp : mp = 4 * 1224 + 3 * 288 := by omega
  have hbudget := family_weight_le cycles singles pairs ws wp ms mp 12
    (fun a ha => hsUniform a (hsMem a ha))
    (fun b hb => hpUniform b (hpMem b hb))
    (fun c hc => by
      rw [haccount c hc]
      exact fixedCycle_bound (hsub c hc) (hcompat c hc))
  rw [hms, hmp, hcycles] at hbudget
  change singles.length * 2880 + pairs.length * 5760 ≤ 5040 * 12 at hbudget
  omega

end Kneser3.KG83.Katona.Average
