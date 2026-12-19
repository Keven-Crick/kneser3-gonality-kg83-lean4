import Kneser3.Count

namespace Kneser3

set_option maxHeartbeats 1500000

variable {n : Nat}

/-- Sum of squared 1-incidences of A. -/
noncomputable def D1 (A : Side (TripleV n)) : Int :=
  tot (List.finRange n) (fun i => inc1 A i * inc1 A i)

/-- Sum of squared 2-incidences of A. -/
noncomputable def D2 (A : Side (TripleV n)) : Int :=
  tot (pairs n) (fun p => inc2 A p * inc2 A p)

/-- Up-operator from 2-subsets to 3-subsets. -/
noncomputable def U2 (g : PairV n → Int) (x : TripleV n) : Int :=
  tot (pairs n) (fun p => bit (has2 x p) * g p)

/-- Down-operator from 2-subsets to 1-subsets. -/
noncomputable def D2g (g : PairV n → Int) (i : Fin n) : Int :=
  tot (pairs n) (fun p => bit (pHas p i) * g p)

/-- Up-operator from 1-subsets to 2-subsets. -/
noncomputable def U1 (h : Fin n → Int) (p : PairV n) : Int :=
  tot (List.finRange n) (fun i => bit (pHas p i) * h i)

/-- Up-operator from 1-subsets to 3-subsets. -/
noncomputable def U13 (h : Fin n → Int) (x : TripleV n) : Int :=
  tot (List.finRange n) (fun i => bit (has1 x i) * h i)

theorem inc1_mass (A : Side (TripleV n)) :
    tot (List.finRange n) (inc1 A) = 3 * size (KG3 n) A := by
  unfold inc1 size
  simp only [bit_and]
  rw [swap]
  simp only [tscale, triple_three, tright]
  rw [Int.mul_comm]

theorem inc2_mass (A : Side (TripleV n)) :
    tot (pairs n) (inc2 A) = 3 * size (KG3 n) A := by
  unfold inc2 size
  simp only [bit_and]
  rw [swap]
  simp only [tscale, triple_three_pairs, tright]
  rw [Int.mul_comm]

theorem inc2_down (A : Side (TripleV n)) (i : Fin n) :
    D2g (inc2 A) i = 2 * inc1 A i := by
  unfold D2g inc2 inc1 size
  have hrew (p : PairV n) :
      bit (pHas p i) * tot (KG3 n).vs (fun x => bit (A x ∧ has2 x p)) =
      tot (KG3 n).vs (fun x => bit (A x) * (bit (has2 x p) * bit (pHas p i))) := by
    rw [← tscale]
    apply teq
    intro x
    rw [bit_and]
    grind
  simp only [hrew]
  rw [swap]
  have hinner (x : TripleV n) :
      tot (pairs n) (fun p => bit (A x) * (bit (has2 x p) * bit (pHas p i))) =
      2 * bit (A x ∧ has1 x i) := by
    rw [tscale, triple_pairs_through x i, bit_and]
    grind
  simp only [hinner, tscale]

theorem size_bounds (A : Side (TripleV n)) :
    0 ≤ size (KG3 n) A ∧ size (KG3 n) A ≤ choose3 n := by
  constructor
  · exact tpos fun x => by have := b01 (A x); omega
  · rw [← triples_length_eq n]
    change tot (triples n) (fun x => bit (A x)) ≤ ((triples n).length : Int)
    rw [← tone (triples n)]
    exact tle fun x => by have := b01 (A x); omega

theorem cut_plus_twoE (hn : 3 ≤ n) (A : Side (TripleV n)) :
    cut (KG3 n) A + twoE (KG3 n) A = choose3 (n - 3) * size (KG3 n) A := by
  unfold cut twoE size
  rw [← tadd]
  have hrow (x : TripleV n) :
      tot (KG3 n).vs (fun y => bit (A x) * adj (KG3 n) x y * bit (¬ A y)) +
      tot (KG3 n).vs (fun y => bit (A x) * adj (KG3 n) x y * bit (A y)) =
      choose3 (n - 3) * bit (A x) := by
    rw [← tadd]
    have hpt (y : TripleV n) :
        bit (A x) * adj (KG3 n) x y * bit (¬ A y) +
        bit (A x) * adj (KG3 n) x y * bit (A y) =
        bit (A x) * adj (KG3 n) x y := by
      rw [bit_neg]; grind
    simp only [hpt, tscale, degree_formula3 hn x]
    exact Int.mul_comm _ _
  simp only [hrow, tscale]

/-- Exact inclusion-exclusion identity for internal edges in KG(n, 3). -/
theorem twoE_identity (A : Side (TripleV n)) :
    twoE (KG3 n) A =
      size (KG3 n) A * size (KG3 n) A - D1 A + D2 A - size (KG3 n) A := by
  unfold twoE
  have hpt (x y : TripleV n) :
      bit (A x) * adj (KG3 n) x y * bit (A y) =
      bit (A x) * bit (A y)
      - tot (List.finRange n) (fun i => bit (A x ∧ has1 x i) * bit (A y ∧ has1 y i))
      + tot (pairs n) (fun p => bit (A x ∧ has2 x p) * bit (A y ∧ has2 y p))
      - bit (y = x) * (bit (A x) * bit (A y)) := by
    rw [adj_ie x y]
    have t1 : bit (A x) * tot (List.finRange n) (fun i => bit (has1 x i) * bit (has1 y i)) * bit (A y) =
        tot (List.finRange n) (fun i => bit (A x ∧ has1 x i) * bit (A y ∧ has1 y i)) := by
      rw [← tscale, ← tright]
      apply teq
      intro i
      simp only [bit_and]
      grind
    have t2 : bit (A x) * tot (pairs n) (fun p => bit (has2 x p) * bit (has2 y p)) * bit (A y) =
        tot (pairs n) (fun p => bit (A x ∧ has2 x p) * bit (A y ∧ has2 y p)) := by
      rw [← tscale, ← tright]
      apply teq
      intro p
      simp only [bit_and]
      grind
    rw [← t1, ← t2]
    grind
  simp only [hpt, tsub, tadd]
  have s0 : tot (KG3 n).vs (fun x => tot (KG3 n).vs (fun y => bit (A x) * bit (A y))) =
      size (KG3 n) A * size (KG3 n) A := by
    unfold size; simp only [tscale, tright]
  have s1 : tot (KG3 n).vs (fun x => tot (KG3 n).vs (fun y =>
      tot (List.finRange n) (fun i => bit (A x ∧ has1 x i) * bit (A y ∧ has1 y i)))) = D1 A := by
    have hinner (x : TripleV n) :
        tot (KG3 n).vs (fun y => tot (List.finRange n) (fun i => bit (A x ∧ has1 x i) * bit (A y ∧ has1 y i))) =
        tot (List.finRange n) (fun i => bit (A x ∧ has1 x i) * inc1 A i) := by
      rw [swap]; apply teq; intro i; unfold inc1 size; rw [tscale]
    simp only [hinner]
    rw [swap]
    unfold D1 inc1 size
    apply teq
    intro i
    rw [tright]
  have s2 : tot (KG3 n).vs (fun x => tot (KG3 n).vs (fun y =>
      tot (pairs n) (fun p => bit (A x ∧ has2 x p) * bit (A y ∧ has2 y p)))) = D2 A := by
    have hinner (x : TripleV n) :
        tot (KG3 n).vs (fun y => tot (pairs n) (fun p => bit (A x ∧ has2 x p) * bit (A y ∧ has2 y p))) =
        tot (pairs n) (fun p => bit (A x ∧ has2 x p) * inc2 A p) := by
      rw [swap]; apply teq; intro p; unfold inc2 size; rw [tscale]
    simp only [hinner]
    rw [swap]
    unfold D2 inc2 size
    apply teq
    intro p
    rw [tright]
  have s3 : tot (KG3 n).vs (fun x => tot (KG3 n).vs (fun y =>
      bit (y = x) * (bit (A x) * bit (A y)))) = size (KG3 n) A := by
    have hrow (x : TripleV n) :
        tot (KG3 n).vs (fun y => bit (y = x) * (bit (A x) * bit (A y))) = bit (A x) := by
      rw [delta x (fun y => bit (A x) * bit (A y)) (KG3 n).nodup ((KG3 n).full x)]
      rcases b01 (A x) with h | h <;> rw [h] <;> decide
    simp only [hrow]
    rfl
  rw [s0, s1, s2, s3]

/-- Pure-integer Johnson up-down norm identity: ||U2 g||^2 = (n - 4)||g||^2 + ||D2g g||^2. -/
theorem up_down_norm (g : PairV n → Int) :
    tot (triples n) (fun x => U2 g x * U2 g x) =
      ((n : Int) - 4) * tot (pairs n) (fun p => g p * g p) +
      tot (List.finRange n) (fun i => D2g g i * D2g g i) := by
  have lhs_exp : tot (triples n) (fun x => U2 g x * U2 g x) =
      tot (pairs n) (fun p => tot (pairs n) (fun q =>
        g p * g q * tot (triples n) (fun x => bit (has2 x p) * bit (has2 x q)))) := by
    have h1 (x : TripleV n) : U2 g x * U2 g x =
        tot (pairs n) (fun p => tot (pairs n) (fun q =>
          g p * g q * (bit (has2 x p) * bit (has2 x q)))) := by
      unfold U2
      rw [← tright]
      apply teq; intro p
      rw [← tscale]
      apply teq; intro q
      grind
    simp only [h1]
    rw [swap]
    apply teq; intro p
    rw [swap]
    apply teq; intro q
    rw [tscale]
  have rhs_exp : tot (List.finRange n) (fun i => D2g g i * D2g g i) =
      tot (pairs n) (fun p => tot (pairs n) (fun q =>
        g p * g q * tot (List.finRange n) (fun i => bit (pHas p i) * bit (pHas q i)))) := by
    have h1 (i : Fin n) : D2g g i * D2g g i =
        tot (pairs n) (fun p => tot (pairs n) (fun q =>
          g p * g q * (bit (pHas p i) * bit (pHas q i)))) := by
      unfold D2g
      rw [← tright]
      apply teq; intro p
      rw [← tscale]
      apply teq; intro q
      grind
    simp only [h1]
    rw [swap]
    apply teq; intro p
    rw [swap]
    apply teq; intro q
    rw [tscale]
  have hdiff : tot (triples n) (fun x => U2 g x * U2 g x) -
      tot (List.finRange n) (fun i => D2g g i * D2g g i) =
      ((n : Int) - 4) * tot (pairs n) (fun p => g p * g p) := by
    rw [lhs_exp, rhs_exp, ← tsub]
    have hrow (p : PairV n) :
        tot (pairs n) (fun q => g p * g q * tot (triples n) (fun x => bit (has2 x p) * bit (has2 x q))) -
        tot (pairs n) (fun q => g p * g q * tot (List.finRange n) (fun i => bit (pHas p i) * bit (pHas q i))) =
        ((n : Int) - 4) * (g p * g p) := by
      rw [← tsub]
      have hpt (q : PairV n) :
          g p * g q * tot (triples n) (fun x => bit (has2 x p) * bit (has2 x q)) -
          g p * g q * tot (List.finRange n) (fun i => bit (pHas p i) * bit (pHas q i)) =
          bit (q = p) * (((n : Int) - 4) * (g p * g q)) := by
        have hi := triple_pair_inter p q
        have hsym : bit (p = q) = bit (q = p) := bit_iff eq_comm
        rw [hsym] at hi
        rw [← Int.mul_sub, hi]
        grind
      simp only [hpt, delta p _ (pairs_nodup n) (pairs_full p)]
    simp only [hrow, tscale]
  omega

/-- Centered 2-incidence vector G(p) orthogonal to all 1-incidences and constants. -/
noncomputable def centeredG (A : Side (TripleV n)) (p : PairV n) : Int :=
  ((n : Int) - 1) * ((n : Int) - 2) * inc2 A p
  - 2 * ((n : Int) - 1) * (inc1 A p.val.1 + inc1 A p.val.2)
  + 6 * size (KG3 n) A

theorem centeredG_down_zero (A : Side (TripleV n)) (i : Fin n) :
    D2g (centeredG A) i = 0 := by
  unfold D2g centeredG
  have hsplit (p : PairV n) :
      bit (pHas p i) *
        (((n : Int) - 1) * ((n : Int) - 2) * inc2 A p
         - 2 * ((n : Int) - 1) * (inc1 A p.val.1 + inc1 A p.val.2)
         + 6 * size (KG3 n) A) =
      (((n : Int) - 1) * ((n : Int) - 2)) * (bit (pHas p i) * inc2 A p)
      - (2 * ((n : Int) - 1)) * (bit (pHas p i) * (inc1 A p.val.1 + inc1 A p.val.2))
      + (6 * size (KG3 n) A) * bit (pHas p i) := by grind
  simp only [hsplit, tadd, tsub, tscale]
  have s1 : tot (pairs n) (fun p => bit (pHas p i) * inc2 A p) = 2 * inc1 A i :=
    inc2_down A i
  have s2 : tot (pairs n) (fun p => bit (pHas p i) * (inc1 A p.val.1 + inc1 A p.val.2)) =
      ((n : Int) - 2) * inc1 A i + 3 * size (KG3 n) A := by
    have hrew (p : PairV n) :
        bit (pHas p i) * (inc1 A p.val.1 + inc1 A p.val.2) =
        tot (List.finRange n) (fun j => bit (pHas p i) * bit (pHas p j) * inc1 A j) := by
      rw [← rollPair p (inc1 A), ← tscale]
      apply teq; intro j; grind
    simp only [hrew]
    rw [swap]
    have hinner (j : Fin n) :
        tot (pairs n) (fun p => bit (pHas p i) * bit (pHas p j) * inc1 A j) =
        bit (j = i) * (((n : Int) - 2) * inc1 A j) + inc1 A j := by
      rw [tright, pair_elem_inter i j]
      have hsym : bit (i = j) = bit (j = i) := bit_iff eq_comm
      rw [hsym]
      grind
    simp only [hinner, tadd, delta i _ (List.nodup_finRange n) (List.mem_finRange i), inc1_mass A]
  have s3 : tot (pairs n) (fun p => bit (pHas p i)) = (n : Int) - 1 := pair_star_card i
  rw [s1, s2, s3]
  grind

theorem centeredG_sum_zero (A : Side (TripleV n)) :
    tot (pairs n) (centeredG A) = 0 := by
  have h := swap (pairs n) (List.finRange n) (fun p i => bit (pHas p i) * centeredG A p)
  have hl : tot (pairs n) (fun p => tot (List.finRange n) (fun i => bit (pHas p i) * centeredG A p)) =
      2 * tot (pairs n) (centeredG A) := by
    have hrow (p : PairV n) :
        tot (List.finRange n) (fun i => bit (pHas p i) * centeredG A p) = 2 * centeredG A p := by
      rw [tright, pair_two p]
    simp only [hrow, tscale]
  have hr : tot (List.finRange n) (fun i => tot (pairs n) (fun p => bit (pHas p i) * centeredG A p)) = 0 := by
    have hrow (i : Fin n) : tot (pairs n) (fun p => bit (pHas p i) * centeredG A p) = 0 :=
      centeredG_down_zero A i
    simp only [hrow, tzero]
  rw [hl, hr] at h
  omega

theorem centeredG_dot_inc2 (A : Side (TripleV n)) :
    ((n : Int) - 1) * ((n : Int) - 2) * tot (pairs n) (fun p => centeredG A p * inc2 A p) =
      tot (pairs n) (fun p => centeredG A p * centeredG A p) := by
  have horth1 : tot (pairs n) (fun p => centeredG A p * (inc1 A p.val.1 + inc1 A p.val.2)) = 0 := by
    have hrew (p : PairV n) :
        centeredG A p * (inc1 A p.val.1 + inc1 A p.val.2) =
        tot (List.finRange n) (fun i => (bit (pHas p i) * centeredG A p) * inc1 A i) := by
      rw [← rollPair p (inc1 A), ← tscale]
      apply teq; intro i; grind
    simp only [hrew]
    rw [swap]
    have hrow (i : Fin n) :
        tot (pairs n) (fun p => (bit (pHas p i) * centeredG A p) * inc1 A i) = 0 := by
      rw [tright]
      change D2g (centeredG A) i * inc1 A i = 0
      rw [centeredG_down_zero A i, Int.zero_mul]
    simp only [hrow, tzero]
  have h1 : tot (pairs n) (fun p => centeredG A p * centeredG A p) =
      ((n : Int) - 1) * ((n : Int) - 2) * tot (pairs n) (fun p => centeredG A p * inc2 A p)
      - 2 * ((n : Int) - 1) * tot (pairs n) (fun p => centeredG A p * (inc1 A p.val.1 + inc1 A p.val.2))
      + 6 * size (KG3 n) A * tot (pairs n) (centeredG A) := by
    have hpt (p : PairV n) :
        centeredG A p * centeredG A p =
        (((n : Int) - 1) * ((n : Int) - 2)) * (centeredG A p * inc2 A p)
        - (2 * ((n : Int) - 1)) * (centeredG A p * (inc1 A p.val.1 + inc1 A p.val.2))
        + (6 * size (KG3 n) A) * centeredG A p := by
      conv => lhs; arg 2; unfold centeredG
      grind
    simp only [hpt, tadd, tsub, tscale]
  rw [horth1, centeredG_sum_zero A] at h1
  omega

theorem centeredG_norm_formula (A : Side (TripleV n)) :
    tot (pairs n) (fun p => centeredG A p * centeredG A p) =
      ((n : Int) - 1) * ((n : Int) - 2) *
        (((n : Int) - 1) * ((n : Int) - 2) * D2 A
         - 4 * ((n : Int) - 1) * D1 A
         + 18 * (size (KG3 n) A * size (KG3 n) A)) := by
  rw [← centeredG_dot_inc2 A]
  apply congrArg (((n : Int) - 1) * ((n : Int) - 2) * ·)
  have hpt (p : PairV n) :
      centeredG A p * inc2 A p =
      (((n : Int) - 1) * ((n : Int) - 2)) * (inc2 A p * inc2 A p)
      - (2 * ((n : Int) - 1)) * (inc2 A p * (inc1 A p.val.1 + inc1 A p.val.2))
      + (6 * size (KG3 n) A) * inc2 A p := by
    unfold centeredG; grind
  simp only [hpt, tadd, tsub, tscale]
  have s2 : tot (pairs n) (fun p => inc2 A p * (inc1 A p.val.1 + inc1 A p.val.2)) = 2 * D1 A := by
    have hrew (p : PairV n) :
        inc2 A p * (inc1 A p.val.1 + inc1 A p.val.2) =
        tot (List.finRange n) (fun i => (bit (pHas p i) * inc2 A p) * inc1 A i) := by
      rw [← rollPair p (inc1 A), ← tscale]
      apply teq; intro i; grind
    simp only [hrew]
    rw [swap]
    have hrow (i : Fin n) :
        tot (pairs n) (fun p => (bit (pHas p i) * inc2 A p) * inc1 A i) =
        2 * (inc1 A i * inc1 A i) := by
      rw [tright]
      change D2g (inc2 A) i * inc1 A i = _
      rw [inc2_down A i]
      grind
    simp only [hrow, tscale]
    rfl
  rw [s2, inc2_mass A]
  unfold D2
  grind

/-- Pure-integer upper-spectrum bound on ||centeredG||^2 (recovering Lovasz lambda_2 = n - 5). -/
theorem centeredG_bound (hn : 4 ≤ n) (A : Side (TripleV n)) :
    choose3 n * (((n : Int) - 1) * ((n : Int) - 2) * D2 A
                 - 4 * ((n : Int) - 1) * D1 A
                 + 18 * (size (KG3 n) A * size (KG3 n) A)) ≤
    ((n : Int) - 4) * ((n : Int) - 1) * ((n : Int) - 2) *
      size (KG3 n) A * (choose3 n - size (KG3 n) A) := by
  let V : Int := choose3 n
  let s : Int := size (KG3 n) A
  let G := centeredG A
  let Gn : Int := tot (pairs n) (fun p => G p * G p)
  have hV_pos : 0 < V := by
    have h6 := six_choose3 n
    have hp := Int.mul_pos (Int.mul_pos (show (0 : Int) < n by omega) (show (0 : Int) < (n : Int) - 1 by omega))
      (show (0 : Int) < (n : Int) - 2 by omega)
    omega
  have hs_bnd := size_bounds A
  have hGn_nn : 0 ≤ Gn := tpos fun p => sq_nonneg_int (G p)
  have hfac_pos : 0 < ((n : Int) - 1) * ((n : Int) - 2) :=
    Int.mul_pos (by omega) (by omega)
  have hnorm : Gn = ((n : Int) - 1) * ((n : Int) - 2) *
      (((n : Int) - 1) * ((n : Int) - 2) * D2 A
       - 4 * ((n : Int) - 1) * D1 A + 18 * (s * s)) := centeredG_norm_formula A
  by_cases hG0 : Gn = 0
  · have hzero : ((n : Int) - 1) * ((n : Int) - 2) * D2 A
        - 4 * ((n : Int) - 1) * D1 A + 18 * (s * s) = 0 := by
      have := hnorm; rw [hG0] at this
      rcases Int.mul_eq_zero.mp this.symm with h | h
      · omega
      · exact h
    rw [hzero, Int.mul_zero]
    have h1 : 0 ≤ ((n : Int) - 4) * ((n : Int) - 1) * ((n : Int) - 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    exact Int.mul_nonneg (Int.mul_nonneg h1 hs_bnd.1) (by omega)
  · have hGn_pos : 0 < Gn := by omega
    have hcs := integer_cs_pair (triples n) (U2 G) (fun x => V * bit (A x) - s)
    have hU2_sum : tot (triples n) (U2 G) = 0 := by
      unfold U2
      rw [swap]
      have hrow (p : PairV n) : tot (triples n) (fun x => bit (has2 x p) * G p) =
          ((n : Int) - 2) * G p := by
        rw [tright, triple_pair_card p]
      simp only [hrow, tscale]; dsimp only [G]; rw [centeredG_sum_zero A, Int.mul_zero]
    have hU2_sq : tot (triples n) (fun x => U2 G x * U2 G x) = ((n : Int) - 4) * Gn := by
      rw [up_down_norm G]
      have hz : tot (List.finRange n) (fun i => D2g G i * D2g G i) = 0 := by
        have hrow (i : Fin n) : D2g G i * D2g G i = 0 := by
          rw [centeredG_down_zero A i]; decide
        simp only [hrow, tzero]
      rw [hz, Int.add_zero]
    have hB_sq : tot (triples n) (fun x => (V * bit (A x) - s) * (V * bit (A x) - s)) =
        V * s * (V - s) := by
      have hpt (x : TripleV n) :
          (V * bit (A x) - s) * (V * bit (A x) - s) =
          (V * V - 2 * V * s) * bit (A x) + s * s := by
        rcases b01 (A x) with h | h <;> rw [h] <;> grind
      simp only [hpt, tadd, tscale, tconst, triples_length_eq n]
      change (V * V - 2 * V * s) * s + s * (V * s) = V * s * (V - s)
      grind
    have hdot : tot (triples n) (fun x => U2 G x * (V * bit (A x) - s)) =
        V * tot (pairs n) (fun p => G p * inc2 A p) := by
      have hpt (x : TripleV n) :
          U2 G x * (V * bit (A x) - s) =
          V * (bit (A x) * U2 G x) - s * U2 G x := by grind
      simp only [hpt, tsub, tscale, hU2_sum, Int.mul_zero, Int.sub_zero]
      apply congrArg (V * ·)
      have hrew (x : TripleV n) :
          bit (A x) * U2 G x = tot (pairs n) (fun p => G p * bit (A x ∧ has2 x p)) := by
        unfold U2; rw [← tscale]; apply teq; intro p; rw [bit_and]; grind
      simp only [hrew]
      rw [swap]
      apply teq; intro p; rw [tscale]; rfl
    rw [hU2_sq, hB_sq, hdot] at hcs
    have hmul := mul_le_mul_nonneg_left (sq_nonneg_int (((n : Int) - 1) * ((n : Int) - 2))) hcs
    have hrewL : (((n : Int) - 1) * ((n : Int) - 2)) * (((n : Int) - 1) * ((n : Int) - 2)) *
        (V * tot (pairs n) (fun p => G p * inc2 A p) *
         (V * tot (pairs n) (fun p => G p * inc2 A p))) =
        (V * Gn) * (V * Gn) := by
      have hd := centeredG_dot_inc2 A
      change ((n : Int) - 1) * ((n : Int) - 2) * tot (pairs n) (fun p => G p * inc2 A p) = Gn at hd
      have hsq : (((n : Int) - 1) * ((n : Int) - 2) * tot (pairs n) (fun p => G p * inc2 A p)) *
          (((n : Int) - 1) * ((n : Int) - 2) * tot (pairs n) (fun p => G p * inc2 A p)) = Gn * Gn := by
        rw [hd]
      grind
    rw [hrewL] at hmul
    have hcancel1 : V * Gn ≤
        ((n : Int) - 1) * ((n : Int) - 2) * (((n : Int) - 1) * ((n : Int) - 2)) *
        ((n : Int) - 4) * s * (V - s) := by
      apply le_of_mul_le_mul_pos (Int.mul_pos hV_pos hGn_pos)
      have hrewR : V * Gn * (((n : Int) - 1) * ((n : Int) - 2) * (((n : Int) - 1) * ((n : Int) - 2)) *
          ((n : Int) - 4) * s * (V - s)) =
          (((n : Int) - 1) * ((n : Int) - 2)) * (((n : Int) - 1) * ((n : Int) - 2)) *
          (((n : Int) - 4) * Gn * (V * s * (V - s))) := by grind
      rw [hrewR]
      exact hmul
    apply le_of_mul_le_mul_pos hfac_pos
    have hL : ((n : Int) - 1) * ((n : Int) - 2) *
        (V * (((n : Int) - 1) * ((n : Int) - 2) * D2 A
              - 4 * ((n : Int) - 1) * D1 A + 18 * (s * s))) = V * Gn := by
      rw [hnorm]; grind
    have hR : ((n : Int) - 1) * ((n : Int) - 2) *
        (((n : Int) - 4) * ((n : Int) - 1) * ((n : Int) - 2) * s * (V - s)) =
        ((n : Int) - 1) * ((n : Int) - 2) * (((n : Int) - 1) * ((n : Int) - 2)) *
        ((n : Int) - 4) * s * (V - s) := by grind
    rw [hL, hR]
    exact hcancel1

/-- Exact pure-integer Lovasz spectral edge-cut bound for KG(n, 3) (all n >= 7). -/
theorem spectral_cut (hn : 7 ≤ n) (A : Side (TripleV n)) :
    (choose3 (n - 3) - ((n : Int) - 5)) * size (KG3 n) A * (choose3 n - size (KG3 n) A) ≤
    choose3 n * cut (KG3 n) A := by
  let V : Int := choose3 n
  let d : Int := choose3 (n - 3)
  let s : Int := size (KG3 n) A
  let c : Int := cut (KG3 n) A
  have hG := centeredG_bound (by omega) A
  have hcs1 : 9 * (s * s) ≤ (n : Int) * D1 A := by
    have h := integer_cs (List.finRange n) (inc1 A)
    rw [List.length_finRange, inc1_mass A] at h
    unfold D1
    grind
  have hcut_eq : D2 A = d * s - c - s * s + D1 A + s := by
    have h1 := cut_plus_twoE (by omega) A
    have h2 := twoE_identity A
    change c + twoE (KG3 n) A = d * s at h1
    change twoE (KG3 n) A = s * s - D1 A + D2 A - s at h2
    omega
  have hn_pos : (0 : Int) < n := by omega
  have hV_pos : 0 < V := by
    have h6 := six_choose3 n
    have hp := Int.mul_pos (Int.mul_pos (show (0 : Int) < n by omega) (show (0 : Int) < (n : Int) - 1 by omega))
      (show (0 : Int) < (n : Int) - 2 by omega)
    omega
  have hG_n : (n : Int) * (V * (((n : Int) - 1) * ((n : Int) - 2) * D2 A
      - 4 * ((n : Int) - 1) * D1 A + 18 * (s * s))) ≤
      (n : Int) * (((n : Int) - 4) * ((n : Int) - 1) * ((n : Int) - 2) * s * (V - s)) :=
    mul_le_mul_nonneg_left (show (0 : Int) ≤ n by omega) hG
  have hcoeff_nn : 0 ≤ V * ((n : Int) - 1) * ((n : Int) - 6) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hV_pos) (by omega)) (by omega)
  have hD1_bnd := mul_le_mul_nonneg_left hcoeff_nn hcs1
  have h6V := six_choose3 n
  have h6d := six_choose3 (n - 3)
  have hc3 : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
  rw [hc3] at h6d
  have hstep : (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) *
      ((d - ((n : Int) - 5)) * s * (V - s)) ≤
      (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (V * c) := by
    have halg1 : (n : Int) * (V * (((n : Int) - 1) * ((n : Int) - 2) * D2 A
        - 4 * ((n : Int) - 1) * D1 A + 18 * (s * s))) =
        (n : Int) * V * ((n : Int) - 1) * ((n : Int) - 2) * (d * s - c - s * s + s)
        + V * ((n : Int) - 1) * ((n : Int) - 6) * ((n : Int) * D1 A)
        + 18 * (n : Int) * V * (s * s) := by
      rw [hcut_eq]; grind
    have halg2 : (n : Int) * V * ((n : Int) - 1) * ((n : Int) - 2) * (d * s - s * s + s)
        + V * ((n : Int) - 1) * ((n : Int) - 6) * (9 * (s * s))
        + 18 * (n : Int) * V * (s * s)
        - (n : Int) * (((n : Int) - 4) * ((n : Int) - 1) * ((n : Int) - 2) * s * (V - s)) =
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((d - ((n : Int) - 5)) * s * (V - s)) := by
      change 6 * V = (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) at h6V
      change 6 * d = ((n : Int) - 3) * (((n : Int) - 3) - 1) * (((n : Int) - 3) - 2) at h6d
      grind
    rw [halg1] at hG_n
    have hcomb : (n : Int) * V * ((n : Int) - 1) * ((n : Int) - 2) * (d * s - s * s + s)
        + V * ((n : Int) - 1) * ((n : Int) - 6) * (9 * (s * s))
        + 18 * (n : Int) * V * (s * s)
        - (n : Int) * (((n : Int) - 4) * ((n : Int) - 1) * ((n : Int) - 2) * s * (V - s)) ≤
        (n : Int) * V * ((n : Int) - 1) * ((n : Int) - 2) * c := by
      have hlin : (n : Int) * V * ((n : Int) - 1) * ((n : Int) - 2) * (d * s - c - s * s + s) =
          (n : Int) * V * ((n : Int) - 1) * ((n : Int) - 2) * (d * s - s * s + s)
          - (n : Int) * V * ((n : Int) - 1) * ((n : Int) - 2) * c := by grind
      rw [hlin] at hG_n
      omega
    rw [halg2] at hcomb
    have hR : (n : Int) * V * ((n : Int) - 1) * ((n : Int) - 2) * c =
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (V * c) := by grind
    rw [hR] at hcomb
    exact hcomb
  have hden_pos : 0 < (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) :=
    Int.mul_pos (Int.mul_pos hn_pos (by omega)) (by omega)
  exact le_of_mul_le_mul_pos hden_pos hstep

/-- Centered 1-incidence vector h(i) = n * inc1 A i - 3 * s. -/
noncomputable def centeredH (A : Side (TripleV n)) (i : Fin n) : Int :=
  (n : Int) * inc1 A i - 3 * size (KG3 n) A

noncomputable def Hnorm (A : Side (TripleV n)) : Int :=
  tot (List.finRange n) (fun i => centeredH A i * centeredH A i)

theorem centeredH_sum_zero (A : Side (TripleV n)) :
    tot (List.finRange n) (centeredH A) = 0 := by
  unfold centeredH
  rw [tsub, tscale, tconst, List.length_finRange, inc1_mass A]
  grind

theorem D1_eq_Hnorm (A : Side (TripleV n)) :
    (n : Int) * (n : Int) * D1 A =
      9 * (n : Int) * (size (KG3 n) A * size (KG3 n) A) + Hnorm A := by
  unfold Hnorm centeredH D1
  have hpt (i : Fin n) :
      ((n : Int) * inc1 A i - 3 * size (KG3 n) A) *
      ((n : Int) * inc1 A i - 3 * size (KG3 n) A) =
      ((n : Int) * (n : Int)) * (inc1 A i * inc1 A i)
      - (6 * (n : Int) * size (KG3 n) A) * inc1 A i
      + 9 * (size (KG3 n) A * size (KG3 n) A) := by grind
  simp only [hpt, tadd, tsub, tscale, tconst, List.length_finRange, inc1_mass A]
  grind

theorem centeredH_bound (hn : 3 ≤ n) (A : Side (TripleV n)) :
    2 * choose3 n * Hnorm A ≤
      (n : Int) * (n : Int) * ((n : Int) - 2) * ((n : Int) - 3) *
      size (KG3 n) A * (choose3 n - size (KG3 n) A) := by
  let V : Int := choose3 n
  let s : Int := size (KG3 n) A
  let h := centeredH A
  let H : Int := Hnorm A
  have hV_pos : 0 < V := by
    have h6 := six_choose3 n
    have hp := Int.mul_pos (Int.mul_pos (show (0 : Int) < n by omega) (show (0 : Int) < (n : Int) - 1 by omega))
      (show (0 : Int) < (n : Int) - 2 by omega)
    omega
  have hs_bnd := size_bounds A
  have hH_nn : 0 ≤ H := tpos fun i => sq_nonneg_int (h i)
  by_cases hH0 : H = 0
  · change 2 * V * H ≤ _
    rw [hH0, Int.mul_zero]
    have h1 : 0 ≤ (n : Int) * (n : Int) * ((n : Int) - 2) * ((n : Int) - 3) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
    exact Int.mul_nonneg (Int.mul_nonneg h1 hs_bnd.1) (by omega)
  · have hH_pos : 0 < H := by omega
    have hcs := integer_cs_pair (triples n) (U13 h) (fun x => V * bit (A x) - s)
    have hU_sum : tot (triples n) (U13 h) = 0 := by
      unfold U13
      rw [swap]
      have hrow (i : Fin n) : tot (triples n) (fun x => bit (has1 x i) * h i) =
          choose2 (n - 1) * h i := by
        rw [tright, triple_star_card i]
      simp only [hrow, tscale]; dsimp only [h]; rw [centeredH_sum_zero A, Int.mul_zero]
    have hU_sq : 2 * tot (triples n) (fun x => U13 h x * U13 h x) =
        ((n : Int) - 2) * ((n : Int) - 3) * H := by
      have hexp : tot (triples n) (fun x => U13 h x * U13 h x) =
          (choose2 (n - 1) - ((n : Int) - 2)) * H := by
        have h1 (x : TripleV n) : U13 h x * U13 h x =
            tot (List.finRange n) (fun i => tot (List.finRange n) (fun j =>
              h i * h j * (bit (has1 x i) * bit (has1 x j)))) := by
          unfold U13; rw [← tright]; apply teq; intro i; rw [← tscale]; apply teq; intro j; grind
        simp only [h1]
        rw [swap]
        have hrow (i : Fin n) :
            tot (triples n) (fun x => tot (List.finRange n) (fun j =>
              h i * h j * (bit (has1 x i) * bit (has1 x j)))) =
            (choose2 (n - 1) - ((n : Int) - 2)) * (h i * h i) := by
          rw [swap]
          have hpt (j : Fin n) :
              tot (triples n) (fun x => h i * h j * (bit (has1 x i) * bit (has1 x j))) =
              bit (j = i) * ((choose2 (n - 1) - ((n : Int) - 2)) * (h i * h j))
              + (((n : Int) - 2) * h i) * h j := by
            rw [tscale, triple_elem_inter i j]
            have hsym : bit (i = j) = bit (j = i) := bit_iff eq_comm
            rw [hsym]; grind
          simp only [hpt, tadd, delta i _ (List.nodup_finRange n) (List.mem_finRange i), tscale]
          dsimp only [h]; rw [centeredH_sum_zero A, Int.mul_zero, Int.add_zero]
        simp only [hrow, tscale]
        rfl
      rw [hexp]
      have h2 := two_choose2 (n - 1)
      have hc1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
      rw [hc1] at h2
      grind
    have hB_sq : tot (triples n) (fun x => (V * bit (A x) - s) * (V * bit (A x) - s)) =
        V * s * (V - s) := by
      have hpt (x : TripleV n) :
          (V * bit (A x) - s) * (V * bit (A x) - s) =
          (V * V - 2 * V * s) * bit (A x) + s * s := by
        rcases b01 (A x) with hk | hk <;> rw [hk] <;> grind
      simp only [hpt, tadd, tscale, tconst, triples_length_eq n]
      change (V * V - 2 * V * s) * s + s * (V * s) = V * s * (V - s)
      grind
    have hdot : (n : Int) * tot (triples n) (fun x => U13 h x * (V * bit (A x) - s)) = V * H := by
      have hpt (x : TripleV n) :
          U13 h x * (V * bit (A x) - s) = V * (bit (A x) * U13 h x) - s * U13 h x := by grind
      simp only [hpt, tsub, tscale, hU_sum, Int.mul_zero, Int.sub_zero]
      have hrew (x : TripleV n) :
          bit (A x) * U13 h x = tot (List.finRange n) (fun i => h i * bit (A x ∧ has1 x i)) := by
        unfold U13; rw [← tscale]; apply teq; intro i; rw [bit_and]; grind
      simp only [hrew]
      rw [swap]
      have hrow (i : Fin n) :
          tot (triples n) (fun x => h i * bit (A x ∧ has1 x i)) = h i * inc1 A i := by
        rw [tscale]; rfl
      simp only [hrow]
      have hnh : (n : Int) * tot (List.finRange n) (fun i => h i * inc1 A i) = H := by
        rw [← tscale]
        have hp (i : Fin n) : (n : Int) * (h i * inc1 A i) = h i * h i + (3 * s) * h i := by
          change (n : Int) * (h i * inc1 A i) = h i * ((n : Int) * inc1 A i - 3 * s) + (3 * s) * h i
          grind
        simp only [hp, tadd, tscale]
        dsimp only [h, H, Hnorm]; rw [centeredH_sum_zero A, Int.mul_zero, Int.add_zero]
      calc
        (n : Int) * (V * tot (List.finRange n) (fun i => h i * inc1 A i))
            = V * ((n : Int) * tot (List.finRange n) (fun i => h i * inc1 A i)) := by grind
        _ = V * H := by rw [hnh]
    rw [hB_sq] at hcs
    have hmul := mul_le_mul_nonneg_left (show (0 : Int) ≤ 2 * (n : Int) * (n : Int) by
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) hcs
    have hL : 2 * (n : Int) * (n : Int) *
        (tot (triples n) (fun x => U13 h x * (V * bit (A x) - s)) *
         tot (triples n) (fun x => U13 h x * (V * bit (A x) - s))) =
        (V * H) * (2 * V * H) := by
      have hsq : ((n : Int) * tot (triples n) (fun x => U13 h x * (V * bit (A x) - s))) *
          ((n : Int) * tot (triples n) (fun x => U13 h x * (V * bit (A x) - s))) = (V * H) * (V * H) := by
        rw [hdot]
      grind
    have hR : 2 * (n : Int) * (n : Int) *
        (tot (triples n) (fun x => U13 h x * U13 h x) * (V * s * (V - s))) =
        (V * H) * ((n : Int) * (n : Int) * ((n : Int) - 2) * ((n : Int) - 3) * s * (V - s)) := by
      have hu := hU_sq
      grind
    rw [hL, hR] at hmul
    exact le_of_mul_le_mul_pos (Int.mul_pos hV_pos hH_pos) hmul

/-- Pure-integer Bessel projection lower bound on D2 A onto span{1, U1(centeredH)}. -/
theorem d2_proj_lower (hn : 3 ≤ n) (A : Side (TripleV n)) :
    18 * (n : Int) * ((n : Int) - 2) * (size (KG3 n) A * size (KG3 n) A)
      + 4 * ((n : Int) - 1) * Hnorm A ≤
    (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * D2 A := by
  let s : Int := size (KG3 n) A
  let h := centeredH A
  let H : Int := Hnorm A
  let v : PairV n → Int := U1 h
  let c0 : Int := (n : Int) * ((n : Int) - 1) * ((n : Int) - 2)
  let c1 : Int := 6 * ((n : Int) - 2) * s
  let c2 : Int := 2 * ((n : Int) - 1)
  have hnn : 0 ≤ tot (pairs n) (fun p =>
      (c0 * inc2 A p - c1 - c2 * v p) * (c0 * inc2 A p - c1 - c2 * v p)) :=
    tpos fun p => sq_nonneg_int _
  have hv_sum : tot (pairs n) v = 0 := by
    unfold v U1
    rw [swap]
    have hrow (i : Fin n) : tot (pairs n) (fun p => bit (pHas p i) * h i) =
        ((n : Int) - 1) * h i := by
      rw [tright, pair_star_card i]
    simp only [hrow, tscale]; dsimp only [h]; rw [centeredH_sum_zero A, Int.mul_zero]
  have hv_sq : tot (pairs n) (fun p => v p * v p) = ((n : Int) - 2) * H := by
    have h1 (p : PairV n) : v p * v p =
        tot (List.finRange n) (fun i => tot (List.finRange n) (fun j =>
          h i * h j * (bit (pHas p i) * bit (pHas p j)))) := by
      unfold v U1; rw [← tright]; apply teq; intro i; rw [← tscale]; apply teq; intro j; grind
    simp only [h1]
    rw [swap]
    have hrow (i : Fin n) :
        tot (pairs n) (fun p => tot (List.finRange n) (fun j =>
          h i * h j * (bit (pHas p i) * bit (pHas p j)))) =
        ((n : Int) - 2) * (h i * h i) := by
      rw [swap]
      have hpt (j : Fin n) :
          tot (pairs n) (fun p => h i * h j * (bit (pHas p i) * bit (pHas p j))) =
          bit (j = i) * (((n : Int) - 2) * (h i * h j)) + h i * h j := by
        rw [tscale, pair_elem_inter i j]
        have hsym : bit (i = j) = bit (j = i) := bit_iff eq_comm
        rw [hsym]; grind
      simp only [hpt, tadd, delta i _ (List.nodup_finRange n) (List.mem_finRange i), tscale]
      dsimp only [h]; rw [centeredH_sum_zero A, Int.mul_zero, Int.add_zero]
    simp only [hrow, tscale]
    rfl
  have hdv : (n : Int) * tot (pairs n) (fun p => inc2 A p * v p) = 2 * H := by
    have hrew (p : PairV n) :
        inc2 A p * v p = tot (List.finRange n) (fun i => (bit (pHas p i) * inc2 A p) * h i) := by
      unfold v U1; rw [← tscale]; apply teq; intro i; grind
    simp only [hrew]
    rw [swap]
    have hrow (i : Fin n) :
        tot (pairs n) (fun p => (bit (pHas p i) * inc2 A p) * h i) = 2 * (inc1 A i * h i) := by
      rw [tright]; change D2g (inc2 A) i * h i = _; rw [inc2_down A i]; grind
    simp only [hrow, tscale]
    have hnh : (n : Int) * tot (List.finRange n) (fun i => inc1 A i * h i) = H := by
      rw [← tscale]
      have hp (i : Fin n) : (n : Int) * (inc1 A i * h i) = h i * h i + (3 * s) * h i := by
        change (n : Int) * (inc1 A i * h i) = ((n : Int) * inc1 A i - 3 * s) * h i + (3 * s) * h i
        grind
      simp only [hp, tadd, tscale]
      dsimp only [h, H, Hnorm]; rw [centeredH_sum_zero A, Int.mul_zero, Int.add_zero]
    calc
      (n : Int) * (2 * tot (List.finRange n) (fun i => inc1 A i * h i))
          = 2 * ((n : Int) * tot (List.finRange n) (fun i => inc1 A i * h i)) := by grind
      _ = 2 * H := by rw [hnh]
  have hexp : tot (pairs n) (fun p =>
      (c0 * inc2 A p - c1 - c2 * v p) * (c0 * inc2 A p - c1 - c2 * v p)) =
      c0 * c0 * D2 A + c1 * c1 * ((pairs n).length : Int) + c2 * c2 * tot (pairs n) (fun p => v p * v p)
      - 2 * c0 * c1 * tot (pairs n) (inc2 A)
      - 2 * c0 * c2 * tot (pairs n) (fun p => inc2 A p * v p)
      + 2 * c1 * c2 * tot (pairs n) v := by
    have hpt (p : PairV n) :
        (c0 * inc2 A p - c1 - c2 * v p) * (c0 * inc2 A p - c1 - c2 * v p) =
        (c0 * c0) * (inc2 A p * inc2 A p)
        + (c1 * c1)
        + (c2 * c2) * (v p * v p)
        - (2 * c0 * c1) * inc2 A p
        - (2 * c0 * c2) * (inc2 A p * v p)
        + (2 * c1 * c2) * v p := by grind
    simp only [hpt, tadd, tsub, tscale, tconst]
    unfold D2
    grind
  rw [hexp, hv_sum, hv_sq, inc2_mass A] at hnn
  have hpc := pairs_count n
  have hfac_pos : 0 < ((n : Int) - 1) * ((n : Int) - 2) := Int.mul_pos (by omega) (by omega)
  apply le_of_mul_le_mul_pos hfac_pos
  have hsimp : ((n : Int) - 1) * ((n : Int) - 2) *
      ((n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * D2 A
       - (18 * (n : Int) * ((n : Int) - 2) * (s * s) + 4 * ((n : Int) - 1) * H)) =
      c0 * c0 * D2 A + c1 * c1 * ((pairs n).length : Int) + c2 * c2 * (((n : Int) - 2) * H)
      - 2 * c0 * c1 * (3 * s)
      - 2 * c0 * c2 * tot (pairs n) (fun p => inc2 A p * v p)
      + 2 * c1 * c2 * 0 := by
    have hprod : 2 * c0 * c2 * tot (pairs n) (fun p => inc2 A p * v p) =
        8 * ((n : Int) - 1) * ((n : Int) - 1) * ((n : Int) - 2) * H := by
      calc
        2 * c0 * c2 * tot (pairs n) (fun p => inc2 A p * v p)
            = 4 * ((n : Int) - 1) * ((n : Int) - 1) * ((n : Int) - 2) *
              ((n : Int) * tot (pairs n) (fun p => inc2 A p * v p)) := by unfold c0 c2; grind
        _ = 4 * ((n : Int) - 1) * ((n : Int) - 1) * ((n : Int) - 2) * (2 * H) := by rw [hdv]
        _ = 8 * ((n : Int) - 1) * ((n : Int) - 1) * ((n : Int) - 2) * H := by grind
    rw [hprod]
    have hpc_sub : c1 * c1 * ((pairs n).length : Int) =
        18 * ((n : Int) - 2) * ((n : Int) - 2) * (n : Int) * ((n : Int) - 1) * (s * s) := by
      unfold c1; grind
    rw [hpc_sub]
    unfold c0 c1 c2
    grind
  rw [← hsimp] at hnn
  have := Int.mul_sub (((n : Int) - 1) * ((n : Int) - 2))
    ((n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * D2 A)
    (18 * (n : Int) * ((n : Int) - 2) * (s * s) + 4 * ((n : Int) - 1) * H)
  dsimp only [s, H] at this hnn
  omega

/-- Pure-integer Lovasz-Hoffman internal-edge lower bound for KG(n, 3) (all n >= 6). -/
theorem hoffman_lower (hn : 6 ≤ n) (A : Side (TripleV n)) :
    (n : Int) * ((n : Int) - 4) * ((n : Int) - 5) *
      size (KG3 n) A * (size (KG3 n) A - choose2 (n - 1)) ≤
    6 * choose3 n * twoE (KG3 n) A := by
  let V : Int := choose3 n
  let s : Int := size (KG3 n) A
  let H : Int := Hnorm A
  have hV_pos : 0 < V := by
    have h6 := six_choose3 n
    have hp := Int.mul_pos (Int.mul_pos (show (0 : Int) < n by omega) (show (0 : Int) < (n : Int) - 1 by omega))
      (show (0 : Int) < (n : Int) - 2 by omega)
    omega
  have hE1 := D1_eq_Hnorm A
  have hI3 := centeredH_bound (by omega) A
  have hI4 := d2_proj_lower (by omega) A
  have hEq := twoE_identity A
  have hI4_mul := mul_le_mul_nonneg_left (show 0 ≤ 2 * V by omega) hI4
  have hI3_mul := mul_le_mul_nonneg_left
    (show 0 ≤ ((n : Int) - 1) * ((n : Int) - 6) by exact Int.mul_nonneg (by omega) (by omega)) hI3
  have h6V := six_choose3 n
  have h2a := two_choose2 (n - 1)
  have hc1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hc1] at h2a
  have hfac_pos : 0 < 2 * (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)) (by omega)) (by omega)
  apply le_of_mul_le_mul_pos hfac_pos
  have hstep : 2 * (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) *
      ((n : Int) * ((n : Int) - 4) * ((n : Int) - 5) * s * (s - choose2 (n - 1))) ≤
      2 * (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (6 * V * twoE (KG3 n) A) := by
    have hlhs : 2 * V * ((n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * twoE (KG3 n) A =
        2 * V * (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (s * s - s)
        - 2 * V * ((n : Int) - 1) * ((n : Int) - 2) * (9 * (n : Int) * (s * s) + H)
        + 2 * V * ((n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * D2 A) := by
      have hd1 : (n : Int) * (n : Int) * D1 A = 9 * (n : Int) * (s * s) + H := hE1
      change twoE (KG3 n) A = s * s - D1 A + D2 A - s at hEq
      rw [hEq]; grind
    have hmid :
        2 * V * (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (s * s - s)
        - 18 * V * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (s * s)
        + 36 * V * (n : Int) * ((n : Int) - 2) * (s * s)
        - ((n : Int) - 1) * ((n : Int) - 6) *
          ((n : Int) * (n : Int) * ((n : Int) - 2) * ((n : Int) - 3) * s * (V - s)) ≤
        2 * V * ((n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * twoE (KG3 n) A := by
      rw [hlhs]
      have hH_comb :
          2 * V * (4 * ((n : Int) - 1) * H) - 2 * V * ((n : Int) - 1) * ((n : Int) - 2) * H =
          - (((n : Int) - 1) * ((n : Int) - 6) * (2 * V * H)) := by grind
      have h1 : 2 * V * (18 * (n : Int) * ((n : Int) - 2) * (s * s) + 4 * ((n : Int) - 1) * H) ≤
          2 * V * ((n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * D2 A) := hI4_mul
      have h2 : ((n : Int) - 1) * ((n : Int) - 6) * (2 * V * H) ≤
          ((n : Int) - 1) * ((n : Int) - 6) *
            ((n : Int) * (n : Int) * ((n : Int) - 2) * ((n : Int) - 3) * s * (V - s)) := hI3_mul
      grind
    have hident : 6 * (2 * V * (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (s * s - s)
        - 18 * V * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (s * s)
        + 36 * V * (n : Int) * ((n : Int) - 2) * (s * s)
        - ((n : Int) - 1) * ((n : Int) - 6) *
          ((n : Int) * (n : Int) * ((n : Int) - 2) * ((n : Int) - 3) * s * (V - s))) =
        2 * (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) *
          ((n : Int) * ((n : Int) - 4) * ((n : Int) - 5) * s * (s - choose2 (n - 1))) := by
      change 6 * V = (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) at h6V
      grind
    have h6mid := mul_le_mul_nonneg_left (show (0 : Int) ≤ 6 by decide) hmid
    rw [hident] at h6mid
    have hR : 6 * (2 * V * ((n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * twoE (KG3 n) A) =
        2 * (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (6 * V * twoE (KG3 n) A) := by grind
    rw [hR] at h6mid
    exact h6mid
  exact hstep

def Independent3 (A : Side (TripleV n)) : Prop :=
  ∀ x y, A x → A y → (KG3 n).edge x y ≠ true

/-- Pure-integer Erdos-Ko-Rado theorem for 3-subsets (all n >= 6) via Hoffman bound. -/
theorem ekr_three (hn : 6 ≤ n) {A : Side (TripleV n)} (hi : Independent3 A) :
    size (KG3 n) A ≤ choose2 (n - 1) := by
  have hz : twoE (KG3 n) A = 0 := by
    unfold twoE
    have hpt (x y : TripleV n) : bit (A x) * adj (KG3 n) x y * bit (A y) = 0 := by
      by_cases hx : A x
      · by_cases hy : A y
        · have hne := hi x y hx hy
          have hfalse : (KG3 n).edge x y = false := by
            cases h : (KG3 n).edge x y
            · rfl
            · exact False.elim (hne h)
          simp [adj, hfalse]
        · simp [hy]
      · simp [hx]
    simp only [hpt, tzero]
  have hlow := hoffman_lower hn A
  rw [hz, Int.mul_zero] at hlow
  apply Classical.byContradiction
  intro hgt
  have hs_bnd := size_bounds A
  have hc_pos : 0 < (n : Int) * ((n : Int) - 4) * ((n : Int) - 5) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have h2a := two_choose2 (n - 1)
  have hc1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hc1] at h2a
  have ha_nn : 0 ≤ choose2 (n - 1) := by
    have hp : 0 ≤ ((n : Int) - 1) * (((n : Int) - 1) - 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hs_pos : 0 < size (KG3 n) A := by omega
  have hdiff_pos : 0 < size (KG3 n) A - choose2 (n - 1) := by omega
  have hprod_pos : 0 < (n : Int) * ((n : Int) - 4) * ((n : Int) - 5) *
      size (KG3 n) A * (size (KG3 n) A - choose2 (n - 1)) :=
    Int.mul_pos (Int.mul_pos hc_pos hs_pos) hdiff_pos
  omega

end Kneser3
