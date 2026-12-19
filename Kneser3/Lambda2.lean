import Kneser3.Spectral

namespace Kneser3

set_option maxHeartbeats 1500000

variable {V : Type}

theorem edges_valid (G : Graph V) : Scramble G (edgeEggs G) := by
  intro C hc
  obtain ⟨x, y, h, rfl⟩ := (edge_mem G).mp hc
  refine ⟨⟨x, Or.inl rfl⟩, ?_⟩
  rintro A ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
  refine ⟨a, b, ha, hb, h1, h2, ?_⟩
  unfold outside at h2
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | contradiction | exact h | exact (G.symm _ _).trans h

theorem two_size (G : Graph V) {x y : V} (h : x ≠ y) :
    size G (fun z => z = x ∨ z = y) = 2 := by
  have H (z : V) : bit (z = x ∨ z = y) = bit (z = x) + bit (z = y) := by
    have no : ¬ (z = x ∧ z = y) := fun e => h (e.1.symm.trans e.2)
    rw [bit_or, bit_n no, Int.sub_zero]
  unfold size
  simp only [H, tadd, single _ G.nodup (G.full _)]
  decide

theorem side_big_edge (G : Graph V) {A : Side V}
    (h : ∃ C ∈ edgeEggs G, inside C A) : 2 ≤ size G A := by
  obtain ⟨C, hC, hi⟩ := h
  obtain ⟨x, y, e, rfl⟩ := (edge_mem G).mp hC
  have ne : x ≠ y := by intro r; subst y; simp [G.loop] at e
  rw [← two_size G ne]
  apply tle
  intro z
  by_cases hz : z = x ∨ z = y
  · rw [bit_y hz, bit_y (hi z hz)]
    exact Int.le_refl _
  · rw [bit_n hz]
    have := b01 (A z)
    omega

theorem pair_cut_reg (G : Graph V) {d : Int} (hd : ∀ x, tot G.vs (adj G x) = d)
    {x y : V} (e : G.edge x y = true) :
    cut G (fun z => z = x ∨ z = y) = 2 * d - 2 := by
  have ne : x ≠ y := by intro r; subst y; simp [G.loop] at e
  have hadd (z : V) : bit (z = x ∨ z = y) = bit (z = x) + bit (z = y) := by
    have no : ¬ (z = x ∧ z = y) := fun h => ne (h.1.symm.trans h.2)
    rw [bit_or, bit_n no, Int.sub_zero]
  unfold cut
  have hrow (u : V) :
      tot G.vs (fun v => bit (u = x ∨ u = y) * adj G u v * bit (¬ (v = x ∨ v = y))) =
      bit (u = x ∨ u = y) * (d - adj G u x - adj G u y) := by
    have hpt (v : V) :
        bit (u = x ∨ u = y) * adj G u v * bit (¬ (v = x ∨ v = y)) =
        bit (u = x ∨ u = y) * (adj G u v - bit (v = x) * adj G u v - bit (v = y) * adj G u v) := by
      rw [bit_neg, hadd v]; grind
    simp only [hpt, tscale, tsub, hd u, delta _ _ G.nodup (G.full _)]
  simp only [hrow]
  simp only [hadd, Int.add_mul, tadd, delta _ _ G.nodup (G.full _)]
  rw [adj_swap G y x]
  simp [adj, G.loop, e] <;> omega

theorem side_eq_of_sub_eq_size (G : Graph V) {A B : Side V}
    (hsub : inside B A) (heq : size G B = size G A) : ∀ z, A z ↔ B z := by
  intro z
  constructor
  · intro haz
    apply Classical.byContradiction
    intro hnb
    have hlt : size G B < size G A := by
      apply tlt
      · intro w _
        by_cases hbw : B w
        · simp [hbw, hsub w hbw]
        · rw [bit_n hbw]; have := b01 (A w); omega
      · exact ⟨z, G.full z, by simp [hnb, haz]⟩
    omega
  · exact hsub z

theorem cut_congr (G : Graph V) {A B : Side V} (h : ∀ z, A z ↔ B z) :
    cut G A = cut G B := by
  unfold cut
  apply teq; intro x; apply teq; intro y
  rw [bit_iff (h x), bit_iff (not_congr (h y))]

variable {n : Nat}

theorem cut_exact_two (hn : 3 ≤ n) {A : Side (TripleV n)}
    (hC : ∃ C ∈ edgeEggs (KG3 n), inside C A) (hs : size (KG3 n) A = 2) :
    cut (KG3 n) A = 2 * choose3 (n - 3) - 2 := by
  obtain ⟨C, hc, hsub⟩ := hC
  obtain ⟨x, y, e, rfl⟩ := (edge_mem (KG3 n)).mp hc
  have ne : x ≠ y := by intro r; subst y; simp [(KG3 n).loop] at e
  have h2 : size (KG3 n) (fun z => z = x ∨ z = y) = 2 := two_size (KG3 n) ne
  have heq : ∀ z, A z ↔ (z = x ∨ z = y) :=
    side_eq_of_sub_eq_size (KG3 n) hsub (by omega)
  rw [cut_congr (KG3 n) heq]
  exact pair_cut_reg (KG3 n) (degree_formula3 hn) e

theorem spectral_monotone_3 {V s : Int} (hlo : 3 ≤ s) (hhi : s ≤ V - 3) :
    3 * (V - 3) ≤ s * (V - s) := by
  have h : 0 ≤ (s - 3) * (V - 3 - s) := Int.mul_nonneg (by omega) (by omega)
  have heq : s * (V - s) - 3 * (V - 3) = (s - 3) * (V - 3 - s) := by grind
  omega

/-- Degree-6 Horner polynomial certifying spectral lambda_2-optimality for all n >= 8. -/
theorem lambda2_poly (hn : 8 ≤ n) :
    (2 * choose3 (n - 3) - 2) * choose3 n ≤
    3 * (choose3 (n - 3) - ((n : Int) - 5)) * (choose3 n - 3) := by
  let m : Int := (n : Int) - 8
  have hm : 0 ≤ m := by omega
  have h6V := six_choose3 n
  have h6d := six_choose3 (n - 3)
  have hc3 : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
  rw [hc3] at h6d
  have hpoly : 36 * (3 * (choose3 (n - 3) - ((n : Int) - 5)) * (choose3 n - 3)
      - (2 * choose3 (n - 3) - 2) * choose3 n) =
      3780 + m * (10158 + m * (7996 + m * (2661 + m * (427 + m * (33 + m))))) := by
    have hn_eq : (n : Int) = m + 8 := by omega
    rw [hn_eq] at h6V h6d
    rw [hn_eq]
    grind
  have hnn : 0 ≤ 3780 + m * (10158 + m * (7996 + m * (2661 + m * (427 + m * (33 + m))))) := by
    have p1 : 0 ≤ 33 + m := by omega
    have p2 : 0 ≤ 427 + m * (33 + m) := Int.add_nonneg (by decide) (Int.mul_nonneg hm p1)
    have p3 : 0 ≤ 2661 + m * (427 + m * (33 + m)) := Int.add_nonneg (by decide) (Int.mul_nonneg hm p2)
    have p4 : 0 ≤ 7996 + m * (2661 + m * (427 + m * (33 + m))) := Int.add_nonneg (by decide) (Int.mul_nonneg hm p3)
    have p5 : 0 ≤ 10158 + m * (7996 + m * (2661 + m * (427 + m * (33 + m)))) :=
      Int.add_nonneg (by decide) (Int.mul_nonneg hm p4)
    exact Int.add_nonneg (by decide) (Int.mul_nonneg hm p5)
  omega

theorem mu1_nonneg (hn : 7 ≤ n) : 0 ≤ choose3 (n - 3) - ((n : Int) - 5) := by
  let m : Int := (n : Int) - 7
  have hm : 0 ≤ m := by omega
  have h6d := six_choose3 (n - 3)
  have hc3 : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
  rw [hc3] at h6d
  have hp : 6 * (choose3 (n - 3) - ((n : Int) - 5)) = 12 + m * (20 + m * (9 + m)) := by
    have hn_eq : (n : Int) = m + 7 := by omega
    rw [hn_eq] at h6d; rw [hn_eq]; grind
  have hnn : 0 ≤ 12 + m * (20 + m * (9 + m)) :=
    Int.add_nonneg (by decide) (Int.mul_nonneg hm
      (Int.add_nonneg (by decide) (Int.mul_nonneg hm (by omega))))
  omega

/-- Every 2-restricted edge-cut of KG(n, 3) has size at least 2*choose3(n-3) - 2 for all n >= 8. -/
theorem lambda2_lower (hn : 8 ≤ n) :
    eggGE (KG3 n) (edgeEggs (KG3 n)) (2 * choose3 (n - 3) - 2) := by
  intro A ⟨hIn, hOut⟩
  have h2lo : 2 ≤ size (KG3 n) A := side_big_edge (KG3 n) hIn
  have h2hi : 2 ≤ size (KG3 n) (outside A) := side_big_edge (KG3 n) hOut
  rw [size_out] at h2hi
  change 2 ≤ ((triples n).length : Int) - size (KG3 n) A at h2hi
  rw [triples_length_eq] at h2hi
  by_cases hs2 : size (KG3 n) A = 2
  · rw [cut_exact_two (by omega) hIn hs2]
    exact Int.le_refl _
  · by_cases hsV2 : size (KG3 n) A = choose3 n - 2
    · have hOut2 : size (KG3 n) (outside A) = 2 := by
        rw [size_out]
        change ((triples n).length : Int) - size (KG3 n) A = 2
        rw [triples_length_eq]; omega
      rw [← cut_out (KG3 n) A, cut_exact_two (by omega) hOut hOut2]
      exact Int.le_refl _
    · have h3lo : 3 ≤ size (KG3 n) A := by omega
      have h3hi : size (KG3 n) A ≤ choose3 n - 3 := by omega
      have hV_pos : 0 < choose3 n := by
        have h6 := six_choose3 n
        have hp := Int.mul_pos (Int.mul_pos (show (0 : Int) < n by omega) (show (0 : Int) < (n : Int) - 1 by omega))
          (show (0 : Int) < (n : Int) - 2 by omega)
        omega
      have hspec := spectral_cut (by omega) A
      have hmono := spectral_monotone_3 h3lo h3hi
      have hmu := mu1_nonneg (n := n) (by omega)
      have h1 : (choose3 (n - 3) - ((n : Int) - 5)) * (3 * (choose3 n - 3)) ≤
          (choose3 (n - 3) - ((n : Int) - 5)) * (size (KG3 n) A * (choose3 n - size (KG3 n) A)) :=
        mul_le_mul_nonneg_left hmu hmono
      have hpoly := lambda2_poly hn
      have hchain : choose3 n * (2 * choose3 (n - 3) - 2) ≤ choose3 n * cut (KG3 n) A := by
        have ha : (choose3 (n - 3) - ((n : Int) - 5)) * (3 * (choose3 n - 3)) =
            3 * (choose3 (n - 3) - ((n : Int) - 5)) * (choose3 n - 3) := by grind
        have hb : (choose3 (n - 3) - ((n : Int) - 5)) * (size (KG3 n) A * (choose3 n - size (KG3 n) A)) =
            (choose3 (n - 3) - ((n : Int) - 5)) * size (KG3 n) A * (choose3 n - size (KG3 n) A) := by grind
        have hc : choose3 n * (2 * choose3 (n - 3) - 2) = (2 * choose3 (n - 3) - 2) * choose3 n := by grind
        omega
      exact le_of_mul_le_mul_pos hV_pos hchain

/-- Helper constructor for an explicit TripleV n from three ordered Nat indices < n. -/
def mkT {n : Nat} (a b c : Nat) (hab : a < b) (hbc : b < c) (hcn : c < n) : TripleV n :=
  ⟨(⟨a, Nat.lt_trans (Nat.lt_trans hab hbc) hcn⟩,
    ⟨b, Nat.lt_trans hbc hcn⟩,
    ⟨c, hcn⟩), ⟨hab, hbc⟩⟩

/-- Attainment of 2*choose3(n-3) - 2 by isolating the single edge ({0,1,2}, {3,4,5}). -/
theorem lambda2_attained (hn : 8 ≤ n) :
    ∃ A : Side (TripleV n), Splits (edgeEggs (KG3 n)) A ∧
      cut (KG3 n) A = 2 * choose3 (n - 3) - 2 := by
  let t012 := mkT (n := n) 0 1 2 (by decide) (by decide) (by omega)
  let t345 := mkT (n := n) 3 4 5 (by decide) (by decide) (by omega)
  let t013 := mkT (n := n) 0 1 3 (by decide) (by decide) (by omega)
  let t246 := mkT (n := n) 2 4 6 (by decide) (by decide) (by omega)
  have he1 : (KG3 n).edge t012 t345 = true := by
    change disj3 t012 t345 = true
    unfold disj3 t012 t345 mkT
    rw [decide_eq_true_iff]
    simp [Fin.ext_iff]
  have he2 : (KG3 n).edge t013 t246 = true := by
    change disj3 t013 t246 = true
    unfold disj3 t013 t246 mkT
    rw [decide_eq_true_iff]
    simp [Fin.ext_iff]
  let A : Side (TripleV n) := fun z => z = t012 ∨ z = t345
  refine ⟨A, ⟨?_, ?_⟩, pair_cut_reg (KG3 n) (degree_formula3 (by omega)) he1⟩
  · exact ⟨A, (edge_mem (KG3 n)).mpr ⟨t012, t345, he1, rfl⟩, fun _ h => h⟩
  · refine ⟨fun z => z = t013 ∨ z = t246, (edge_mem (KG3 n)).mpr ⟨t013, t246, he2, rfl⟩, ?_⟩
    intro z hz
    unfold outside A
    intro hA
    rcases hz with rfl | rfl <;> rcases hA with h | h
    · have := congrArg (fun t : TripleV n => t.val.2.2.val) h; simp [t013, t012, mkT] at this
    · have := congrArg (fun t : TripleV n => t.val.1.val) h; simp [t013, t345, mkT] at this
    · have := congrArg (fun t : TripleV n => t.val.1.val) h; simp [t246, t012, mkT] at this
    · have := congrArg (fun t : TripleV n => t.val.1.val) h; simp [t246, t345, mkT] at this

/-- Unconditional resolution of Ballinas et al. Conjecture 5.5 (lambda_2-optimality) for KG(n, 3), all n >= 8. -/
theorem lambda2_exact (hn : 8 ≤ n) :
    eggGE (KG3 n) (edgeEggs (KG3 n)) (2 * choose3 (n - 3) - 2) ∧
    ∃ A, Splits (edgeEggs (KG3 n)) A ∧ cut (KG3 n) A = 2 * choose3 (n - 3) - 2 :=
  ⟨lambda2_lower hn, lambda2_attained hn⟩

/-- Star complement cover3 i = {x : i not in x}. -/
def cover3 (i : Fin n) : Side (TripleV n) := fun x => ¬ has1 x i

theorem cover3_hits (i : Fin n) : Hits (edgeEggs (KG3 n)) (cover3 i) := by
  intro C hc
  obtain ⟨x, y, e, rfl⟩ := (edge_mem (KG3 n)).mp hc
  by_cases hx : has1 x i
  · refine ⟨y, Or.inr rfl, ?_⟩
    have hdisj := (edge3_iff x y).mp e
    unfold cover3
    rcases hx with rfl | rfl | rfl
    · exact hdisj.1
    · exact hdisj.2.1
    · exact hdisj.2.2
  · exact ⟨x, Or.inl rfl, hx⟩

theorem cover3_size (i : Fin n) : size (KG3 n) (cover3 i) = choose3 (n - 1) := by
  change size (KG3 n) (outside (fun x => has1 x i)) = choose3 (n - 1)
  have hn1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [size_out]
  have hs : size (KG3 n) (fun x => has1 x i) = choose2 (n - 1) := triple_star_card i
  rw [hs, target_formula3 hn1]

theorem edge_hit_lower (hn : 6 ≤ n) : hitGE (KG3 n) (edgeEggs (KG3 n)) (choose3 (n - 1)) := by
  intro A hA
  have hi : Independent3 (outside A) := by
    intro x y hx hy e
    obtain ⟨z, hz, p⟩ := hA _ ((edge_mem (KG3 n)).mpr ⟨x, y, e, rfl⟩)
    rcases hz with rfl | rfl
    · exact hx p
    · exact hy p
  have h := ekr_three hn hi
  rw [size_out] at h
  have ht := target_formula3 (n := n) (by omega)
  omega

theorem edge_hit_exact (hn : 6 ≤ n) :
    hitGE (KG3 n) (edgeEggs (KG3 n)) (choose3 (n - 1)) ∧
    ∃ H, Hits (edgeEggs (KG3 n)) H ∧ size (KG3 n) H = choose3 (n - 1) :=
  ⟨edge_hit_lower hn, cover3 ⟨0, by omega⟩, cover3_hits ⟨0, by omega⟩, cover3_size ⟨0, by omega⟩⟩

/-- Upper bound dgon(KG(n, 3)) <= choose3(n - 1) for all n >= 6 via star-complement divisor. -/
theorem upper_winning3 (hn : 6 ≤ n) : attainable (KG3 n) (choose3 (n - 1)) := by
  let i : Fin n := ⟨0, by omega⟩
  refine ⟨ones (cover3 i), ones_eff _, winning_cover (KG3 n) (cover3_hits i) ?_, cover3_size i⟩
  intro x
  rw [degree_formula3 (by omega)]
  have h6 := six_choose3 (n - 3)
  have hc3 : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
  rw [hc3] at h6
  have hp := Int.mul_pos (Int.mul_pos (show (0 : Int) < (n : Int) - 3 by omega)
    (show (0 : Int) < (n : Int) - 4 by omega)) (show (0 : Int) < (n : Int) - 5 by omega)
  have h6e : 6 * choose3 (n - 3) = ((n : Int) - 3) * ((n : Int) - 4) * ((n : Int) - 5) := by grind
  omega

/-- Cubic Horner inequality: 2*choose3(n-3) - 2 >= choose3(n-1) for all n >= 12. -/
theorem edge_ge_target_poly (hn : 12 ≤ n) :
    choose3 (n - 1) ≤ 2 * choose3 (n - 3) - 2 := by
  let m : Int := (n : Int) - 12
  have hm : 0 ≤ m := by omega
  have h6d := six_choose3 (n - 3)
  have h6T := six_choose3 (n - 1)
  have hc1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  have hc3 : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
  rw [hc1] at h6T; rw [hc3] at h6d
  have hp : 6 * (2 * choose3 (n - 3) - 2 - choose3 (n - 1)) = 6 + m * (83 + m * (18 + m)) := by
    have hn_eq : (n : Int) = m + 12 := by omega
    rw [hn_eq] at h6d h6T; grind
  have hnn : 0 ≤ 6 + m * (83 + m * (18 + m)) :=
    Int.add_nonneg (by decide) (Int.mul_nonneg hm
      (Int.add_nonneg (by decide) (Int.mul_nonneg hm (by omega))))
  omega

/-- Uniform edge scramble unconditionally determines sn = dgon = choose3(n-1) for all n >= 12. -/
theorem edge_optimal_from_12 (hn : 12 ≤ n) :
    sn (KG3 n) = choose3 (n - 1) ∧ dgon (KG3 n) = choose3 (n - 1) := by
  apply sandwich (KG3 n) _ (upper_winning3 (by omega))
  refine ⟨edgeEggs (KG3 n), edges_valid (KG3 n), edge_hit_lower (by omega), ?_⟩
  intro A hS
  exact Int.le_trans (edge_ge_target_poly hn) (lambda2_lower (by omega) A hS)

/-- Falsifier: at n = 11, the uniform edge scramble has egg-cut 110 < 120 = choose3 10. -/
theorem edge_fails_at_11 :
    ∃ A : Side (TripleV 11), Splits (edgeEggs (KG3 11)) A ∧
      cut (KG3 11) A = 110 ∧ 110 < choose3 10 := by
  obtain ⟨A, hS, hcut⟩ := lambda2_attained (n := 11) (by decide)
  have hv : 2 * choose3 (11 - 3) - 2 = 110 := by decide
  have hlt : (110 : Int) < choose3 10 := by decide
  exact ⟨A, hS, hcut.trans hv, hlt⟩

/-- Unconditional bounds on the remaining open case KG(8, 3): 18 <= sn(KG(8, 3)) <= dgon(KG(8, 3)) <= 35. -/
theorem edge_bounds_eight : 18 ≤ sn (KG3 8) ∧ dgon (KG3 8) ≤ 35 := by
  constructor
  · apply (sn_max (KG3 8)).2
    refine ⟨edgeEggs (KG3 8), edges_valid (KG3 8), ?_, ?_⟩
    · intro A hA
      have h := edge_hit_lower (n := 8) (by decide) A hA
      have hv : (18 : Int) ≤ choose3 (8 - 1) := by decide
      omega
    · intro A hS
      have h := lambda2_lower (n := 8) (by decide) A hS
      have hv : 2 * choose3 (8 - 3) - 2 = 18 := by decide
      omega
  · have h := (gon_min (KG3 8)).2 _ (upper_winning3 (n := 8) (by decide))
    have hv : choose3 (8 - 1) = 35 := by decide
    omega

end Kneser3
