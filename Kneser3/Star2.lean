import Kneser3.Lambda2

namespace Kneser3

set_option maxHeartbeats 1500000

variable {V : Type}

theorem star2_mem [DecidableEq V] (G : Graph V) {C : Side V} :
    C ∈ star2Eggs G ↔
      ∃ x y z, G.edge x y = true ∧ G.edge x z = true ∧ y ≠ z ∧
        (fun w => w = x ∨ w = y ∨ w = z) = C := by
  constructor
  · intro h
    simp only [star2Eggs, List.mem_flatMap, List.mem_filter, List.mem_map,
      Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨x, _, y, ⟨_, hxy⟩, z, ⟨_, hxz, hyz⟩, hC⟩ := h
    exact ⟨x, y, z, hxy, hxz, hyz, hC⟩
  · rintro ⟨x, y, z, hxy, hxz, hyz, hC⟩
    simp only [star2Eggs, List.mem_flatMap, List.mem_filter, List.mem_map,
      Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨x, G.full x, y, ⟨G.full y, hxy⟩, z, ⟨G.full z, hxz, hyz⟩, hC⟩

/-- Every 2-star {x, y, z} with center x is a valid connected egg. -/
theorem star2_valid [DecidableEq V] (G : Graph V) : Scramble G (star2Eggs G) := by
  intro C hc
  obtain ⟨x, y, z, hxy, hxz, _, rfl⟩ := (star2_mem G).mp hc
  refine ⟨⟨x, Or.inl rfl⟩, ?_⟩
  rintro A ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
  unfold outside at h2
  by_cases hx : A x
  · rcases hb with h | h | h
    · exact False.elim ((h ▸ h2) hx)
    · exact ⟨x, y, Or.inl rfl, Or.inr (Or.inl rfl), hx, h ▸ h2, hxy⟩
    · exact ⟨x, z, Or.inl rfl, Or.inr (Or.inr rfl), hx, h ▸ h2, hxz⟩
  · rcases ha with h | h | h
    · exact False.elim (hx (h ▸ h1))
    · exact ⟨y, x, Or.inr (Or.inl rfl), Or.inl rfl, h ▸ h1, hx, (G.symm _ _).trans hxy⟩
    · exact ⟨z, x, Or.inr (Or.inr rfl), Or.inl rfl, h ▸ h1, hx, (G.symm _ _).trans hxz⟩

theorem three_size (G : Graph V) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    size G (fun w => w = x ∨ w = y ∨ w = z) = 3 := by
  have H (w : V) : bit (w = x ∨ w = y ∨ w = z) = bit (w = x) + bit (w = y) + bit (w = z) := by
    by_cases e1 : w = x
    · subst e1; simp [hxy, hxz] <;> omega
    · by_cases e2 : w = y
      · subst e2; simp [e1, hyz] <;> omega
      · by_cases e3 : w = z
        · subst e3; simp [e1, e2] <;> omega
        · simp [e1, e2, e3] <;> omega
  unfold size
  simp only [H, tadd, single _ G.nodup (G.full _)]
  decide

theorem side_big_star2 [DecidableEq V] (G : Graph V) {A : Side V}
    (h : ∃ C ∈ star2Eggs G, inside C A) : 3 ≤ size G A := by
  obtain ⟨C, hC, hi⟩ := h
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := (star2_mem G).mp hC
  have nxy : x ≠ y := by intro r; subst y; simp [G.loop] at hxy
  have nxz : x ≠ z := by intro r; subst z; simp [G.loop] at hxz
  rw [← three_size G nxy nxz hyz]
  apply tle
  intro w
  by_cases hw : w = x ∨ w = y ∨ w = z
  · rw [bit_y hw, bit_y (hi w hw)]
    exact Int.le_refl _
  · rw [bit_n hw]
    have := b01 (A w)
    omega

variable {n : Nat}

/-- Degree-6 Horner polynomial certifying 3 * mu1 * (V - 3) >= choose3(n - 1) * V for all n >= 10. -/
theorem star2_cut_poly (hn : 10 ≤ n) :
    choose3 (n - 1) * choose3 n ≤
    3 * (choose3 (n - 3) - ((n : Int) - 5)) * (choose3 n - 3) := by
  let m : Int := (n : Int) - 10
  have hm : 0 ≤ m := by omega
  have h6V := six_choose3 n
  have h6d := six_choose3 (n - 3)
  have h6T := six_choose3 (n - 1)
  have hc1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  have hc3 : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
  rw [hc1] at h6T; rw [hc3] at h6d
  have hpoly : 36 * (3 * (choose3 (n - 3) - ((n : Int) - 5)) * (choose3 n - 3)
      - choose3 (n - 1) * choose3 n) =
      16200 + m * (83898 + m * (48704 + m * (11706 + m * (1406 + m * (84 + 2 * m))))) := by
    have hn_eq : (n : Int) = m + 10 := by omega
    rw [hn_eq] at h6V h6d h6T
    rw [hn_eq]
    grind
  have hnn : 0 ≤ 16200 + m * (83898 + m * (48704 + m * (11706 + m * (1406 + m * (84 + 2 * m))))) := by
    have p1 : 0 ≤ 84 + 2 * m := by omega
    have p2 : 0 ≤ 1406 + m * (84 + 2 * m) := Int.add_nonneg (by decide) (Int.mul_nonneg hm p1)
    have p3 : 0 ≤ 11706 + m * (1406 + m * (84 + 2 * m)) := Int.add_nonneg (by decide) (Int.mul_nonneg hm p2)
    have p4 : 0 ≤ 48704 + m * (11706 + m * (1406 + m * (84 + 2 * m))) :=
      Int.add_nonneg (by decide) (Int.mul_nonneg hm p3)
    have p5 : 0 ≤ 83898 + m * (48704 + m * (11706 + m * (1406 + m * (84 + 2 * m)))) :=
      Int.add_nonneg (by decide) (Int.mul_nonneg hm p4)
    exact Int.add_nonneg (by decide) (Int.mul_nonneg hm p5)
  omega

/-- Every egg-cut of the uniform 2-star scramble on KG(n, 3) has size >= choose3(n - 1) for all n >= 10. -/
theorem star2_cut_lower (hn : 10 ≤ n) :
    eggGE (KG3 n) (star2Eggs (KG3 n)) (choose3 (n - 1)) := by
  intro A ⟨hIn, hOut⟩
  have h3lo : 3 ≤ size (KG3 n) A := side_big_star2 (KG3 n) hIn
  have h3hi : 3 ≤ size (KG3 n) (outside A) := side_big_star2 (KG3 n) hOut
  rw [size_out] at h3hi
  change 3 ≤ ((triples n).length : Int) - size (KG3 n) A at h3hi
  rw [triples_length_eq] at h3hi
  have hV_pos : 0 < choose3 n := by
    have h6 := six_choose3 n
    have hp := Int.mul_pos (Int.mul_pos (show (0 : Int) < n by omega) (show (0 : Int) < (n : Int) - 1 by omega))
      (show (0 : Int) < (n : Int) - 2 by omega)
    omega
  have hspec := spectral_cut (by omega) A
  have hmono := spectral_monotone_3 h3lo (by omega : size (KG3 n) A ≤ choose3 n - 3)
  have hmu := mu1_nonneg (n := n) (by omega)
  have h1 : (choose3 (n - 3) - ((n : Int) - 5)) * (3 * (choose3 n - 3)) ≤
      (choose3 (n - 3) - ((n : Int) - 5)) * (size (KG3 n) A * (choose3 n - size (KG3 n) A)) :=
    mul_le_mul_nonneg_left hmu hmono
  have hpoly := star2_cut_poly hn
  have hchain : choose3 n * choose3 (n - 1) ≤ choose3 n * cut (KG3 n) A := by
    have ha : (choose3 (n - 3) - ((n : Int) - 5)) * (3 * (choose3 n - 3)) =
        3 * (choose3 (n - 3) - ((n : Int) - 5)) * (choose3 n - 3) := by grind
    have hb : (choose3 (n - 3) - ((n : Int) - 5)) * (size (KG3 n) A * (choose3 n - size (KG3 n) A)) =
        (choose3 (n - 3) - ((n : Int) - 5)) * size (KG3 n) A * (choose3 n - size (KG3 n) A) := by grind
    have hc : choose3 n * choose3 (n - 1) = choose3 (n - 1) * choose3 n := by grind
    omega
  exact le_of_mul_le_mul_pos hV_pos hchain

/-- Maximum degree at most 1 (equivalently, 2-star-free) inside KG(n, 3). -/
def DeltaLe1 (U : Side (TripleV n)) : Prop :=
  ∀ x y z, U x → U y → U z → (KG3 n).edge x y = true → (KG3 n).edge x z = true → y = z

/-- Membership in the 6-element ground union of two disjoint 3-subsets a and b. -/
def inAB (a b : TripleV n) (i : Fin n) : Prop := has1 a i ∨ has1 b i

/-- Cell predicate for third elements c outside a union b completing {i, j, c} in U. -/
def cellPred (U : Side (TripleV n)) (a b : TripleV n) (i j c : Fin n) : Prop :=
  ¬ inAB a b c ∧ ∃ x : TripleV n, U x ∧ has1 x i ∧ has1 x j ∧ has1 x c

/-- Number of outside elements c in cell (i, j). -/
noncomputable def cellCard (U : Side (TripleV n)) (a b : TripleV n) (i j : Fin n) : Int :=
  tot (List.finRange n) (fun c => bit (cellPred U a b i j c))

theorem cellCard_nonneg (U : Side (TripleV n)) (a b : TripleV n) (i j : Fin n) :
    0 ≤ cellCard U a b i j :=
  tpos fun c => by have := b01 (cellPred U a b i j c); omega

theorem inAB_card {a b : TripleV n} (hab : (KG3 n).edge a b = true) :
    tot (List.finRange n) (fun c => bit (inAB a b c)) = 6 := by
  have hdisj := (edge3_iff a b).mp hab
  have hpt (c : Fin n) : bit (inAB a b c) = bit (has1 a c) + bit (has1 b c) := by
    unfold inAB
    have hno : ¬ (has1 a c ∧ has1 b c) := by
      rintro ⟨ha, hb⟩
      rcases ha with rfl | rfl | rfl
      · exact hdisj.1 hb
      · exact hdisj.2.1 hb
      · exact hdisj.2.2 hb
    rw [bit_or, bit_n hno, Int.sub_zero]
  simp only [hpt, tadd, triple_three a, triple_three b]
  decide

theorem cellCard_le {a b : TripleV n} (hab : (KG3 n).edge a b = true)
    (U : Side (TripleV n)) (i j : Fin n) :
    cellCard U a b i j ≤ (n : Int) - 6 := by
  have hle : cellCard U a b i j ≤ tot (List.finRange n) (fun c => bit (¬ inAB a b c)) := by
    apply tle
    intro c
    by_cases h : cellPred U a b i j c
    · rw [bit_y h, bit_y h.1]; exact Int.le_refl _
    · rw [bit_n h]; have := b01 (¬ inAB a b c); omega
  have hcompl : tot (List.finRange n) (fun c => bit (¬ inAB a b c)) = (n : Int) - 6 := by
    simp only [bit_neg, tsub, tone, List.length_finRange, inAB_card hab]
  omega

/-- Helper: if x contains pairwise distinct i, j, c, then every element of x is i, j, or c. -/
theorem triple_elems_of_three {x : TripleV n} {i j c : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (hi : has1 x i) (hj : has1 x j) (hc : has1 x c) (u : Fin n) (hu : has1 x u) :
    u = i ∨ u = j ∨ u = c := by
  have h1 := (has1_val x i).mp hi
  have h2 := (has1_val x j).mp hj
  have h3 := (has1_val x c).mp hc
  have h4 := (has1_val x u).mp hu
  have n1 : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have n2 : i.val ≠ c.val := fun e => hic (Fin.ext e)
  have n3 : j.val ≠ c.val := fun e => hjc (Fin.ext e)
  have hx1 : x.val.1.val < x.val.2.1.val := x.property.1
  have hx2 : x.val.2.1.val < x.val.2.2.val := x.property.2
  have hor : u.val = i.val ∨ u.val = j.val ∨ u.val = c.val := by omega
  rcases hor with e | e | e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Fin.ext e))

/-- Helper: two triples {i1, j1, c1} and {i2, j2, c2} from disjoint cells with c1 != c2 are adjacent. -/
theorem cell_triples_adj {a b : TripleV n} (hab : (KG3 n).edge a b = true)
    {i1 i2 j1 j2 c1 c2 : Fin n}
    (ha1 : has1 a i1) (ha2 : has1 a i2) (hb1 : has1 b j1) (hb2 : has1 b j2)
    (hi : i1 ≠ i2) (hj : j1 ≠ j2)
    (hc1 : ¬ inAB a b c1) (hc2 : ¬ inAB a b c2) (hc : c1 ≠ c2)
    {x y : TripleV n}
    (hx1 : has1 x i1) (hx2 : has1 x j1) (hx3 : has1 x c1)
    (hy1 : has1 y i2) (hy2 : has1 y j2) (hy3 : has1 y c2) :
    (KG3 n).edge x y = true := by
  have hdisj := (edge3_iff a b).mp hab
  have ne_ab (p q : Fin n) (hp : has1 a p) (hq : has1 b q) : p ≠ q := by
    intro e; subst e
    rcases hp with rfl | rfl | rfl
    · exact hdisj.1 hq
    · exact hdisj.2.1 hq
    · exact hdisj.2.2 hq
  have h_i1j1 : i1 ≠ j1 := ne_ab i1 j1 ha1 hb1
  have h_i1c1 : i1 ≠ c1 := fun e => hc1 (Or.inl (e ▸ ha1))
  have h_j1c1 : j1 ≠ c1 := fun e => hc1 (Or.inr (e ▸ hb1))
  have h_i2j2 : i2 ≠ j2 := ne_ab i2 j2 ha2 hb2
  have h_i2c2 : i2 ≠ c2 := fun e => hc2 (Or.inl (e ▸ ha2))
  have h_j2c2 : j2 ≠ c2 := fun e => hc2 (Or.inr (e ▸ hb2))
  have hno_share (u : Fin n) (hux : has1 x u) (huy : has1 y u) : False := by
    have sx := triple_elems_of_three h_i1j1 h_i1c1 h_j1c1 hx1 hx2 hx3 u hux
    have sy := triple_elems_of_three h_i2j2 h_i2c2 h_j2c2 hy1 hy2 hy3 u huy
    rcases sx with h | h | h <;> rcases sy with e | e | e
    · exact hi (h.symm.trans e)
    · exact ne_ab i1 j2 ha1 hb2 (h.symm.trans e)
    · exact hc2 (Or.inl ((h.symm.trans e) ▸ ha1))
    · exact (ne_ab i2 j1 ha2 hb1) (e.symm.trans h)
    · exact hj (h.symm.trans e)
    · exact hc2 (Or.inr ((h.symm.trans e) ▸ hb1))
    · exact hc1 (Or.inl ((e.symm.trans h) ▸ ha2))
    · exact hc1 (Or.inr ((e.symm.trans h) ▸ hb2))
    · exact hc (h.symm.trans e)
  apply (edge3_iff x y).mpr
  refine ⟨fun h => hno_share x.val.1 (Or.inl rfl) h,
          fun h => hno_share x.val.2.1 (Or.inr (Or.inl rfl)) h,
          fun h => hno_share x.val.2.2 (Or.inr (Or.inr rfl)) h⟩

/-- Sub-lemma 1: in a Delta <= 1 family, if cell (i1, j1) has size >= 3 then any disjoint cell (i2, j2) is empty. -/
theorem cell_ge3_kills_disj {U : Side (TripleV n)} (hU : DeltaLe1 U)
    {a b : TripleV n} (hab : (KG3 n).edge a b = true)
    {i1 i2 j1 j2 : Fin n}
    (ha1 : has1 a i1) (ha2 : has1 a i2) (hb1 : has1 b j1) (hb2 : has1 b j2)
    (hi : i1 ≠ i2) (hj : j1 ≠ j2)
    (h3 : 3 ≤ cellCard U a b i1 j1) :
    cellCard U a b i2 j2 = 0 := by
  have hnn := cellCard_nonneg U a b i2 j2
  apply Classical.byContradiction
  intro hne0
  have hpos : 1 ≤ cellCard U a b i2 j2 := by omega
  obtain ⟨d, _, hd_out, y, hyU, hy1, hy2, hy3⟩ := exists_of_tot_bit_pos hpos
  obtain ⟨e1, e2, he1d, he2d, he12, hp1, hp2⟩ :=
    exists_two_ne_of_tot_bit_ge3 (List.nodup_finRange n) List.mem_finRange h3 d
  obtain ⟨he1_out, x1, hx1U, hx11, hx12, hx13⟩ := hp1
  obtain ⟨he2_out, x2, hx2U, hx21, hx22, hx23⟩ := hp2
  have hadj1 : (KG3 n).edge y x1 = true :=
    ((KG3 n).symm y x1).trans
      (cell_triples_adj hab ha1 ha2 hb1 hb2 hi hj he1_out hd_out he1d hx11 hx12 hx13 hy1 hy2 hy3)
  have hadj2 : (KG3 n).edge y x2 = true :=
    ((KG3 n).symm y x2).trans
      (cell_triples_adj hab ha1 ha2 hb1 hb2 hi hj he2_out hd_out he2d hx21 hx22 hx23 hy1 hy2 hy3)
  have hxeq : x1 = x2 := hU y x1 x2 hyU hx1U hx2U hadj1 hadj2
  subst hxeq
  have hdisj := (edge3_iff a b).mp hab
  have h_i1j1 : i1 ≠ j1 := by
    intro e; subst e; rcases ha1 with rfl | rfl | rfl
    · exact hdisj.1 hb1
    · exact hdisj.2.1 hb1
    · exact hdisj.2.2 hb1
  have h_i1e1 : i1 ≠ e1 := fun e => he1_out (Or.inl (e ▸ ha1))
  have h_j1e1 : j1 ≠ e1 := fun e => he1_out (Or.inr (e ▸ hb1))
  have hm := triple_elems_of_three h_i1j1 h_i1e1 h_j1e1 hx11 hx12 hx13 e2 hx23
  rcases hm with e | e | e
  · exact he2_out (Or.inl (e ▸ ha1))
  · exact he2_out (Or.inr (e ▸ hb1))
  · exact he12 e.symm

/-- Sub-lemma 2: three mutually disjoint cells cannot have sizes >= 2, >= 2, >= 1 simultaneously. -/
theorem two_two_one_absurd {U : Side (TripleV n)} (hU : DeltaLe1 U)
    {a b : TripleV n} (hab : (KG3 n).edge a b = true)
    {i0 i1 i2 j0 j1 j2 : Fin n}
    (ha0 : has1 a i0) (ha1 : has1 a i1) (ha2 : has1 a i2)
    (hb0 : has1 b j0) (hb1 : has1 b j1) (hb2 : has1 b j2)
    (hi01 : i0 ≠ i1) (hi02 : i0 ≠ i2) (hi12 : i1 ≠ i2)
    (hj01 : j0 ≠ j1) (hj02 : j0 ≠ j2) (hj12 : j1 ≠ j2)
    (hc0 : 2 ≤ cellCard U a b i0 j0)
    (hc1 : 2 ≤ cellCard U a b i1 j1)
    (hc2 : 1 ≤ cellCard U a b i2 j2) : False := by
  obtain ⟨d, _, hd_out, y, hyU, hy1, hy2, hy3⟩ := exists_of_tot_bit_pos hc2
  obtain ⟨e0, he0d, he0_out, x0, hx0U, hx01, hx02, hx03⟩ :=
    exists_ne_of_tot_bit_ge2 (List.nodup_finRange n) List.mem_finRange hc0 d
  obtain ⟨e1, he1d, he1_out, x1, hx1U, hx11, hx12, hx13⟩ :=
    exists_ne_of_tot_bit_ge2 (List.nodup_finRange n) List.mem_finRange hc1 d
  have hadj0 : (KG3 n).edge y x0 = true :=
    ((KG3 n).symm y x0).trans
      (cell_triples_adj hab ha0 ha2 hb0 hb2 hi02 hj02 he0_out hd_out he0d hx01 hx02 hx03 hy1 hy2 hy3)
  have hadj1 : (KG3 n).edge y x1 = true :=
    ((KG3 n).symm y x1).trans
      (cell_triples_adj hab ha1 ha2 hb1 hb2 hi12 hj12 he1_out hd_out he1d hx11 hx12 hx13 hy1 hy2 hy3)
  have hxeq : x0 = x1 := hU y x0 x1 hyU hx0U hx1U hadj0 hadj1
  subst hxeq
  have hdisj := (edge3_iff a b).mp hab
  have h_i1j1 : i1 ≠ j1 := by
    intro e; subst e; rcases ha1 with rfl | rfl | rfl
    · exact hdisj.1 hb1
    · exact hdisj.2.1 hb1
    · exact hdisj.2.2 hb1
  have h_i1e1 : i1 ≠ e1 := fun e => he1_out (Or.inl (e ▸ ha1))
  have h_j1e1 : j1 ≠ e1 := fun e => he1_out (Or.inr (e ▸ hb1))
  have hm := triple_elems_of_three h_i1j1 h_i1e1 h_j1e1 hx11 hx12 hx13 i0 hx01
  rcases hm with e | e | e
  · exact hi01 e
  · rcases ha0 with rfl | rfl | rfl
    · exact hdisj.1 (e ▸ hb1)
    · exact hdisj.2.1 (e ▸ hb1)
    · exact hdisj.2.2 (e ▸ hb1)
  · exact he1_out (Or.inl (e ▸ ha0))

/-- Matching lemma: any 3 mutually disjoint cells of A x B sum to at most n - 6 for all n >= 10. -/
theorem matching_bound (hn : 10 ≤ n) {U : Side (TripleV n)} (hU : DeltaLe1 U)
    {a b : TripleV n} (hab : (KG3 n).edge a b = true)
    {i0 i1 i2 j0 j1 j2 : Fin n}
    (ha0 : has1 a i0) (ha1 : has1 a i1) (ha2 : has1 a i2)
    (hb0 : has1 b j0) (hb1 : has1 b j1) (hb2 : has1 b j2)
    (hi01 : i0 ≠ i1) (hi02 : i0 ≠ i2) (hi12 : i1 ≠ i2)
    (hj01 : j0 ≠ j1) (hj02 : j0 ≠ j2) (hj12 : j1 ≠ j2) :
    cellCard U a b i0 j0 + cellCard U a b i1 j1 + cellCard U a b i2 j2 ≤ (n : Int) - 6 := by
  have hle0 := cellCard_le hab U i0 j0
  have hle1 := cellCard_le hab U i1 j1
  have hle2 := cellCard_le hab U i2 j2
  by_cases g0 : 3 ≤ cellCard U a b i0 j0
  · have z1 := cell_ge3_kills_disj hU hab ha0 ha1 hb0 hb1 hi01 hj01 g0
    have z2 := cell_ge3_kills_disj hU hab ha0 ha2 hb0 hb2 hi02 hj02 g0
    omega
  · by_cases g1 : 3 ≤ cellCard U a b i1 j1
    · have z0 := cell_ge3_kills_disj hU hab ha1 ha0 hb1 hb0 (Ne.symm hi01) (Ne.symm hj01) g1
      have z2 := cell_ge3_kills_disj hU hab ha1 ha2 hb1 hb2 hi12 hj12 g1
      omega
    · by_cases g2 : 3 ≤ cellCard U a b i2 j2
      · have z0 := cell_ge3_kills_disj hU hab ha2 ha0 hb2 hb0 (Ne.symm hi02) (Ne.symm hj02) g2
        have z1 := cell_ge3_kills_disj hU hab ha2 ha1 hb2 hb1 (Ne.symm hi12) (Ne.symm hj12) g2
        omega
      · have hle4 : cellCard U a b i0 j0 + cellCard U a b i1 j1 + cellCard U a b i2 j2 ≤ 4 := by
          apply Classical.byContradiction
          intro h5
          by_cases c2 : 2 ≤ cellCard U a b i2 j2
          · by_cases c1 : 2 ≤ cellCard U a b i1 j1
            · exact two_two_one_absurd hU hab ha1 ha2 ha0 hb1 hb2 hb0
                hi12 (Ne.symm hi01) (Ne.symm hi02) hj12 (Ne.symm hj01) (Ne.symm hj02) c1 c2 (by omega)
            · exact two_two_one_absurd hU hab ha0 ha2 ha1 hb0 hb2 hb1
                hi02 hi01 (Ne.symm hi12) hj02 hj01 (Ne.symm hj12) (by omega) c2 (by omega)
          · exact two_two_one_absurd hU hab ha0 ha1 ha2 hb0 hb1 hb2
              hi01 hi02 hi12 hj01 hj02 hj12 (by omega) (by omega) (by omega)
        omega

/-- At most 20 triples lie entirely inside the 6-element set a union b. -/
theorem inside_ab_le_20 {a b : TripleV n} (hab : (KG3 n).edge a b = true) :
    size (KG3 n) (fun x => inAB a b x.val.1 ∧ inAB a b x.val.2.1 ∧ inAB a b x.val.2.2) ≤ 20 := by
  have hdisj := (edge3_iff a b).mp hab
  have hdisj_ba := (edge3_iff b a).mp (((KG3 n).symm b a).trans hab)
  have hnot_pa (p : PairV n) (hp : has2 a p) (j : Fin n) (hj : has1 b j) : ¬ pHas p j := by
    intro h
    rcases h with rfl | rfl
    · rcases hp.1 with h1 | h1 | h1 <;> rw [h1] at hj <;> first | exact hdisj.1 hj | exact hdisj.2.1 hj | exact hdisj.2.2 hj
    · rcases hp.2 with h1 | h1 | h1 <;> rw [h1] at hj <;> first | exact hdisj.1 hj | exact hdisj.2.1 hj | exact hdisj.2.2 hj
  have hnot_pb (p : PairV n) (hp : has2 b p) (i : Fin n) (hi : has1 a i) : ¬ pHas p i := by
    intro h
    rcases h with rfl | rfl
    · rcases hp.1 with h1 | h1 | h1 <;> rw [h1] at hi <;> first | exact hdisj_ba.1 hi | exact hdisj_ba.2.1 hi | exact hdisj_ba.2.2 hi
    · rcases hp.2 with h1 | h1 | h1 <;> rw [h1] at hi <;> first | exact hdisj_ba.1 hi | exact hdisj_ba.2.1 hi | exact hdisj_ba.2.2 hi
  have hpair_b (p : PairV n) (hp : has2 a p) :
      tot (triples n) (fun x =>
        bit (has2 x p ∧ has1 x b.val.1) + bit (has2 x p ∧ has1 x b.val.2.1) + bit (has2 x p ∧ has1 x b.val.2.2)) = 3 := by
    rw [tadd, tadd,
        triple_pair_elem p b.val.1 (hnot_pa p hp b.val.1 (Or.inl rfl)),
        triple_pair_elem p b.val.2.1 (hnot_pa p hp b.val.2.1 (Or.inr (Or.inl rfl))),
        triple_pair_elem p b.val.2.2 (hnot_pa p hp b.val.2.2 (Or.inr (Or.inr rfl)))]
    decide
  have hpair_a (p : PairV n) (hp : has2 b p) :
      tot (triples n) (fun x =>
        bit (has2 x p ∧ has1 x a.val.1) + bit (has2 x p ∧ has1 x a.val.2.1) + bit (has2 x p ∧ has1 x a.val.2.2)) = 3 := by
    rw [tadd, tadd,
        triple_pair_elem p a.val.1 (hnot_pb p hp a.val.1 (Or.inl rfl)),
        triple_pair_elem p a.val.2.1 (hnot_pb p hp a.val.2.1 (Or.inr (Or.inl rfl))),
        triple_pair_elem p a.val.2.2 (hnot_pb p hp a.val.2.2 (Or.inr (Or.inr rfl)))]
    decide
  have hcov (x : TripleV n) :
      bit (inAB a b x.val.1 ∧ inAB a b x.val.2.1 ∧ inAB a b x.val.2.2) ≤
      bit (x = a) + bit (x = b)
      + (bit (has2 x (p01 a) ∧ has1 x b.val.1) + bit (has2 x (p01 a) ∧ has1 x b.val.2.1) + bit (has2 x (p01 a) ∧ has1 x b.val.2.2))
      + (bit (has2 x (p02 a) ∧ has1 x b.val.1) + bit (has2 x (p02 a) ∧ has1 x b.val.2.1) + bit (has2 x (p02 a) ∧ has1 x b.val.2.2))
      + (bit (has2 x (p12 a) ∧ has1 x b.val.1) + bit (has2 x (p12 a) ∧ has1 x b.val.2.1) + bit (has2 x (p12 a) ∧ has1 x b.val.2.2))
      + (bit (has2 x (p01 b) ∧ has1 x a.val.1) + bit (has2 x (p01 b) ∧ has1 x a.val.2.1) + bit (has2 x (p01 b) ∧ has1 x a.val.2.2))
      + (bit (has2 x (p02 b) ∧ has1 x a.val.1) + bit (has2 x (p02 b) ∧ has1 x a.val.2.1) + bit (has2 x (p02 b) ∧ has1 x a.val.2.2))
      + (bit (has2 x (p12 b) ∧ has1 x a.val.1) + bit (has2 x (p12 b) ∧ has1 x a.val.2.1) + bit (has2 x (p12 b) ∧ has1 x a.val.2.2)) := by
    have hnn_term (P : Prop) : 0 ≤ bit P := by have := b01 P; omega
    by_cases hx : inAB a b x.val.1 ∧ inAB a b x.val.2.1 ∧ inAB a b x.val.2.2
    · rw [bit_y hx]
      have hne := triple_ne x
      have hx1 : has1 x x.val.1 := Or.inl rfl
      have hx2 : has1 x x.val.2.1 := Or.inr (Or.inl rfl)
      have hx3 : has1 x x.val.2.2 := Or.inr (Or.inr rfl)
      have htwo_a (u v w : Fin n) (huv : u ≠ v) (hu : has1 a u) (hv : has1 a v) (hw : has1 b w)
          (hxu : has1 x u) (hxv : has1 x v) (hxw : has1 x w) :
          ∃ p, (p = p01 a ∨ p = p02 a ∨ p = p12 a) ∧ has2 x p ∧ has1 x w := by
        obtain ⟨p, hp⟩ := through2 u v huv
        have hpa : has2 a p := by
          have := (hp p).mpr rfl
          have h12 : (p.val.1 = u ∧ p.val.2 = v) ∨ (p.val.1 = v ∧ p.val.2 = u) := by
            rcases this.1 with e1 | e1 <;> rcases this.2 with e2 | e2
            · exact False.elim (huv (e1.trans e2.symm))
            · exact Or.inl ⟨e1.symm, e2.symm⟩
            · exact Or.inr ⟨e2.symm, e1.symm⟩
            · exact False.elim (huv (e1.trans e2.symm))
          rcases h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨e1 ▸ hu, e2 ▸ hv⟩
          · exact ⟨e1 ▸ hv, e2 ▸ hu⟩
        have hpx : has2 x p := by
          have := (hp p).mpr rfl
          have h12 : (p.val.1 = u ∧ p.val.2 = v) ∨ (p.val.1 = v ∧ p.val.2 = u) := by
            rcases this.1 with e1 | e1 <;> rcases this.2 with e2 | e2
            · exact False.elim (huv (e1.trans e2.symm))
            · exact Or.inl ⟨e1.symm, e2.symm⟩
            · exact Or.inr ⟨e2.symm, e1.symm⟩
            · exact False.elim (huv (e1.trans e2.symm))
          rcases h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨e1 ▸ hxu, e2 ▸ hxv⟩
          · exact ⟨e1 ▸ hxv, e2 ▸ hxu⟩
        exact ⟨p, (has2_iff_subpairs a p).mp hpa, hpx, hxw⟩
      have htwo_b (u v w : Fin n) (huv : u ≠ v) (hu : has1 b u) (hv : has1 b v) (hw : has1 a w)
          (hxu : has1 x u) (hxv : has1 x v) (hxw : has1 x w) :
          ∃ p, (p = p01 b ∨ p = p02 b ∨ p = p12 b) ∧ has2 x p ∧ has1 x w := by
        obtain ⟨p, hp⟩ := through2 u v huv
        have hpb : has2 b p := by
          have := (hp p).mpr rfl
          have h12 : (p.val.1 = u ∧ p.val.2 = v) ∨ (p.val.1 = v ∧ p.val.2 = u) := by
            rcases this.1 with e1 | e1 <;> rcases this.2 with e2 | e2
            · exact False.elim (huv (e1.trans e2.symm))
            · exact Or.inl ⟨e1.symm, e2.symm⟩
            · exact Or.inr ⟨e2.symm, e1.symm⟩
            · exact False.elim (huv (e1.trans e2.symm))
          rcases h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨e1 ▸ hu, e2 ▸ hv⟩
          · exact ⟨e1 ▸ hv, e2 ▸ hu⟩
        have hpx : has2 x p := by
          have := (hp p).mpr rfl
          have h12 : (p.val.1 = u ∧ p.val.2 = v) ∨ (p.val.1 = v ∧ p.val.2 = u) := by
            rcases this.1 with e1 | e1 <;> rcases this.2 with e2 | e2
            · exact False.elim (huv (e1.trans e2.symm))
            · exact Or.inl ⟨e1.symm, e2.symm⟩
            · exact Or.inr ⟨e2.symm, e1.symm⟩
            · exact False.elim (huv (e1.trans e2.symm))
          rcases h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨e1 ▸ hxu, e2 ▸ hxv⟩
          · exact ⟨e1 ▸ hxv, e2 ▸ hxu⟩
        exact ⟨p, (has2_iff_subpairs b p).mp hpb, hpx, hxw⟩
      have h1_of_a (p : PairV n) (hp : p = p01 a ∨ p = p02 a ∨ p = p12 a) (w : Fin n)
          (hw : has1 b w) (hpx : has2 x p) (hxw : has1 x w) :
          1 ≤ (bit (has2 x (p01 a) ∧ has1 x b.val.1) + bit (has2 x (p01 a) ∧ has1 x b.val.2.1) + bit (has2 x (p01 a) ∧ has1 x b.val.2.2))
            + (bit (has2 x (p02 a) ∧ has1 x b.val.1) + bit (has2 x (p02 a) ∧ has1 x b.val.2.1) + bit (has2 x (p02 a) ∧ has1 x b.val.2.2))
            + (bit (has2 x (p12 a) ∧ has1 x b.val.1) + bit (has2 x (p12 a) ∧ has1 x b.val.2.1) + bit (has2 x (p12 a) ∧ has1 x b.val.2.2)) := by
        rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          have := hnn_term (has2 x (p01 a) ∧ has1 x b.val.1) <;>
          have := hnn_term (has2 x (p01 a) ∧ has1 x b.val.2.1) <;>
          have := hnn_term (has2 x (p01 a) ∧ has1 x b.val.2.2) <;>
          have := hnn_term (has2 x (p02 a) ∧ has1 x b.val.1) <;>
          have := hnn_term (has2 x (p02 a) ∧ has1 x b.val.2.1) <;>
          have := hnn_term (has2 x (p02 a) ∧ has1 x b.val.2.2) <;>
          have := hnn_term (has2 x (p12 a) ∧ has1 x b.val.1) <;>
          have := hnn_term (has2 x (p12 a) ∧ has1 x b.val.2.1) <;>
          have := hnn_term (has2 x (p12 a) ∧ has1 x b.val.2.2) <;>
          simp only [bit_y (And.intro hpx hxw)] <;> omega
      have h1_of_b (p : PairV n) (hp : p = p01 b ∨ p = p02 b ∨ p = p12 b) (w : Fin n)
          (hw : has1 a w) (hpx : has2 x p) (hxw : has1 x w) :
          1 ≤ (bit (has2 x (p01 b) ∧ has1 x a.val.1) + bit (has2 x (p01 b) ∧ has1 x a.val.2.1) + bit (has2 x (p01 b) ∧ has1 x a.val.2.2))
            + (bit (has2 x (p02 b) ∧ has1 x a.val.1) + bit (has2 x (p02 b) ∧ has1 x a.val.2.1) + bit (has2 x (p02 b) ∧ has1 x a.val.2.2))
            + (bit (has2 x (p12 b) ∧ has1 x a.val.1) + bit (has2 x (p12 b) ∧ has1 x a.val.2.1) + bit (has2 x (p12 b) ∧ has1 x a.val.2.2)) := by
        rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          have := hnn_term (has2 x (p01 b) ∧ has1 x a.val.1) <;>
          have := hnn_term (has2 x (p01 b) ∧ has1 x a.val.2.1) <;>
          have := hnn_term (has2 x (p01 b) ∧ has1 x a.val.2.2) <;>
          have := hnn_term (has2 x (p02 b) ∧ has1 x a.val.1) <;>
          have := hnn_term (has2 x (p02 b) ∧ has1 x a.val.2.1) <;>
          have := hnn_term (has2 x (p02 b) ∧ has1 x a.val.2.2) <;>
          have := hnn_term (has2 x (p12 b) ∧ has1 x a.val.1) <;>
          have := hnn_term (has2 x (p12 b) ∧ has1 x a.val.2.1) <;>
          have := hnn_term (has2 x (p12 b) ∧ has1 x a.val.2.2) <;>
          simp only [bit_y (And.intro hpx hxw)] <;> omega
      have hnnA : 0 ≤ (bit (has2 x (p01 a) ∧ has1 x b.val.1) + bit (has2 x (p01 a) ∧ has1 x b.val.2.1) + bit (has2 x (p01 a) ∧ has1 x b.val.2.2))
          + (bit (has2 x (p02 a) ∧ has1 x b.val.1) + bit (has2 x (p02 a) ∧ has1 x b.val.2.1) + bit (has2 x (p02 a) ∧ has1 x b.val.2.2))
          + (bit (has2 x (p12 a) ∧ has1 x b.val.1) + bit (has2 x (p12 a) ∧ has1 x b.val.2.1) + bit (has2 x (p12 a) ∧ has1 x b.val.2.2)) := by
        have := hnn_term (has2 x (p01 a) ∧ has1 x b.val.1); have := hnn_term (has2 x (p01 a) ∧ has1 x b.val.2.1)
        have := hnn_term (has2 x (p01 a) ∧ has1 x b.val.2.2); have := hnn_term (has2 x (p02 a) ∧ has1 x b.val.1)
        have := hnn_term (has2 x (p02 a) ∧ has1 x b.val.2.1); have := hnn_term (has2 x (p02 a) ∧ has1 x b.val.2.2)
        have := hnn_term (has2 x (p12 a) ∧ has1 x b.val.1); have := hnn_term (has2 x (p12 a) ∧ has1 x b.val.2.1)
        have := hnn_term (has2 x (p12 a) ∧ has1 x b.val.2.2); omega
      have hnnB : 0 ≤ (bit (has2 x (p01 b) ∧ has1 x a.val.1) + bit (has2 x (p01 b) ∧ has1 x a.val.2.1) + bit (has2 x (p01 b) ∧ has1 x a.val.2.2))
          + (bit (has2 x (p02 b) ∧ has1 x a.val.1) + bit (has2 x (p02 b) ∧ has1 x a.val.2.1) + bit (has2 x (p02 b) ∧ has1 x a.val.2.2))
          + (bit (has2 x (p12 b) ∧ has1 x a.val.1) + bit (has2 x (p12 b) ∧ has1 x a.val.2.1) + bit (has2 x (p12 b) ∧ has1 x a.val.2.2)) := by
        have := hnn_term (has2 x (p01 b) ∧ has1 x a.val.1); have := hnn_term (has2 x (p01 b) ∧ has1 x a.val.2.1)
        have := hnn_term (has2 x (p01 b) ∧ has1 x a.val.2.2); have := hnn_term (has2 x (p02 b) ∧ has1 x a.val.1)
        have := hnn_term (has2 x (p02 b) ∧ has1 x a.val.2.1); have := hnn_term (has2 x (p02 b) ∧ has1 x a.val.2.2)
        have := hnn_term (has2 x (p12 b) ∧ has1 x a.val.1); have := hnn_term (has2 x (p12 b) ∧ has1 x a.val.2.1)
        have := hnn_term (has2 x (p12 b) ∧ has1 x a.val.2.2); omega
      have hnn_xa := hnn_term (x = a)
      have hnn_xb := hnn_term (x = b)
      rcases hx.1 with c1 | c1 <;> rcases hx.2.1 with c2 | c2 <;> rcases hx.2.2 with c3 | c3
      · have hxa : x = a := ((through3_eq x a).mp ⟨c1, c2, c3⟩).symm
        rw [bit_y hxa]; omega
      · obtain ⟨p, hp, hpx, hxw⟩ := htwo_a x.val.1 x.val.2.1 x.val.2.2 hne.1 c1 c2 c3 hx1 hx2 hx3
        have := h1_of_a p hp x.val.2.2 c3 hpx hxw; omega
      · obtain ⟨p, hp, hpx, hxw⟩ := htwo_a x.val.1 x.val.2.2 x.val.2.1 hne.2.1 c1 c3 c2 hx1 hx3 hx2
        have := h1_of_a p hp x.val.2.1 c2 hpx hxw; omega
      · obtain ⟨p, hp, hpx, hxw⟩ := htwo_b x.val.2.1 x.val.2.2 x.val.1 hne.2.2 c2 c3 c1 hx2 hx3 hx1
        have := h1_of_b p hp x.val.1 c1 hpx hxw; omega
      · obtain ⟨p, hp, hpx, hxw⟩ := htwo_a x.val.2.1 x.val.2.2 x.val.1 hne.2.2 c2 c3 c1 hx2 hx3 hx1
        have := h1_of_a p hp x.val.1 c1 hpx hxw; omega
      · obtain ⟨p, hp, hpx, hxw⟩ := htwo_b x.val.1 x.val.2.2 x.val.2.1 hne.2.1 c1 c3 c2 hx1 hx3 hx2
        have := h1_of_b p hp x.val.2.1 c2 hpx hxw; omega
      · obtain ⟨p, hp, hpx, hxw⟩ := htwo_b x.val.1 x.val.2.1 x.val.2.2 hne.1 c1 c2 c3 hx1 hx2 hx3
        have := h1_of_b p hp x.val.2.2 c3 hpx hxw; omega
      · have hxb : x = b := ((through3_eq x b).mp ⟨c1, c2, c3⟩).symm
        rw [bit_y hxb]; omega
    · rw [bit_n hx]
      have := hnn_term (x = a); have := hnn_term (x = b)
      have := hnn_term (has2 x (p01 a) ∧ has1 x b.val.1); have := hnn_term (has2 x (p01 a) ∧ has1 x b.val.2.1)
      have := hnn_term (has2 x (p01 a) ∧ has1 x b.val.2.2); have := hnn_term (has2 x (p02 a) ∧ has1 x b.val.1)
      have := hnn_term (has2 x (p02 a) ∧ has1 x b.val.2.1); have := hnn_term (has2 x (p02 a) ∧ has1 x b.val.2.2)
      have := hnn_term (has2 x (p12 a) ∧ has1 x b.val.1); have := hnn_term (has2 x (p12 a) ∧ has1 x b.val.2.1)
      have := hnn_term (has2 x (p12 a) ∧ has1 x b.val.2.2); have := hnn_term (has2 x (p01 b) ∧ has1 x a.val.1)
      have := hnn_term (has2 x (p01 b) ∧ has1 x a.val.2.1); have := hnn_term (has2 x (p01 b) ∧ has1 x a.val.2.2)
      have := hnn_term (has2 x (p02 b) ∧ has1 x a.val.1); have := hnn_term (has2 x (p02 b) ∧ has1 x a.val.2.1)
      have := hnn_term (has2 x (p02 b) ∧ has1 x a.val.2.2); have := hnn_term (has2 x (p12 b) ∧ has1 x a.val.1)
      have := hnn_term (has2 x (p12 b) ∧ has1 x a.val.2.1); have := hnn_term (has2 x (p12 b) ∧ has1 x a.val.2.2)
      omega
  have hsum := tle (L := triples n) hcov
  simp only [tadd, single _ (triples_nodup n) (triples_full _),
    hpair_b (p01 a) ((has2_iff_subpairs a (p01 a)).mpr (Or.inl rfl)),
    hpair_b (p02 a) ((has2_iff_subpairs a (p02 a)).mpr (Or.inr (Or.inl rfl))),
    hpair_b (p12 a) ((has2_iff_subpairs a (p12 a)).mpr (Or.inr (Or.inr rfl))),
    hpair_a (p01 b) ((has2_iff_subpairs b (p01 b)).mpr (Or.inl rfl)),
    hpair_a (p02 b) ((has2_iff_subpairs b (p02 b)).mpr (Or.inr (Or.inl rfl))),
    hpair_a (p12 b) ((has2_iff_subpairs b (p12 b)).mpr (Or.inr (Or.inr rfl)))] at hsum
  change size (KG3 n) _ ≤ _ at hsum
  omega

/-- Every non-intersecting Delta <= 1 family in KG(n, 3) has size at most 3n + 2 for all n >= 10. -/
theorem delta1_non_indep_bound (hn : 10 ≤ n) {U : Side (TripleV n)} (hU : DeltaLe1 U)
    {a b : TripleV n} (haU : U a) (hbU : U b) (hab : (KG3 n).edge a b = true) :
    size (KG3 n) U ≤ 3 * (n : Int) + 2 := by
  let allIn : Side (TripleV n) := fun x => inAB a b x.val.1 ∧ inAB a b x.val.2.1 ∧ inAB a b x.val.2.2
  have hsplit : size (KG3 n) U ≤ size (KG3 n) allIn + size (KG3 n) (fun x => U x ∧ ¬ allIn x) := by
    unfold size; rw [← tadd]; apply tle; intro x
    by_cases h1 : allIn x <;> by_cases h2 : U x <;> simp [h1, h2] <;> omega
  have h20 : size (KG3 n) allIn ≤ 20 := inside_ab_le_20 hab
  have hdisj := (edge3_iff a b).mp hab
  have ne_ab (i j : Fin n) (hi : has1 a i) (hj : has1 b j) : i ≠ j := by
    intro e; subst e; rcases hi with rfl | rfl | rfl
    · exact hdisj.1 hj
    · exact hdisj.2.1 hj
    · exact hdisj.2.2 hj
  have hcell_sum (i j : Fin n) (hi : has1 a i) (hj : has1 b j) :
      tot (triples n) (fun x => tot (List.finRange n) (fun c =>
        bit (¬ inAB a b c ∧ U x ∧ has1 x i ∧ has1 x j ∧ has1 x c))) =
      cellCard U a b i j := by
    rw [swap]
    unfold cellCard
    apply teq; intro c
    by_cases hc : ¬ inAB a b c
    · have h1 : i ≠ j := ne_ab i j hi hj
      have h2 : i ≠ c := fun e => hc (Or.inl (e ▸ hi))
      have h3 : j ≠ c := fun e => hc (Or.inr (e ▸ hj))
      obtain ⟨x0, hx0⟩ := through3 i j c h1 h2 h3
      have hrew (x : TripleV n) :
          bit (¬ inAB a b c ∧ U x ∧ has1 x i ∧ has1 x j ∧ has1 x c) = bit (x = x0) * bit (U x0) := by
        by_cases hxx : x = x0
        · subst hxx
          have hmem := (hx0 x).mpr rfl
          by_cases hux : U x <;> simp [hc, hmem, hux]
        · have hnm : ¬ (has1 x i ∧ has1 x j ∧ has1 x c) := fun hm => hxx ((hx0 x).mp hm)
          have hnf : ¬ (¬ inAB a b c ∧ U x ∧ has1 x i ∧ has1 x j ∧ has1 x c) := fun h => hnm h.2.2
          simp [hxx, hnf]
      simp only [hrew, delta x0 _ (triples_nodup n) (triples_full x0)]
      apply bit_iff
      constructor
      · intro hu; exact ⟨hc, x0, hu, (hx0 x0).mpr rfl⟩
      · rintro ⟨_, x, hux, hm⟩; rw [← (hx0 x).mp hm]; exact hux
    · have hzero (x : TripleV n) :
          bit (¬ inAB a b c ∧ U x ∧ has1 x i ∧ has1 x j ∧ has1 x c) = 0 := by
        apply bit_n; intro h; exact hc h.1
      have hnp : ¬ cellPred U a b i j c := fun h => hc h.1
      simp only [hzero, tzero, bit_n hnp]
  let rowSum (i j : Fin n) (x : TripleV n) : Int :=
    tot (List.finRange n) (fun c => bit (¬ inAB a b c ∧ U x ∧ has1 x i ∧ has1 x j ∧ has1 x c))
  have hrow_nn (i j : Fin n) (x : TripleV n) : 0 ≤ rowSum i j x :=
    tpos fun c => by have := b01 (¬ inAB a b c ∧ U x ∧ has1 x i ∧ has1 x j ∧ has1 x c); omega
  have hout_le (x : TripleV n) :
      bit (U x ∧ ¬ allIn x) ≤
      rowSum a.val.1 b.val.1 x + rowSum a.val.2.1 b.val.2.1 x + rowSum a.val.2.2 b.val.2.2 x
      + rowSum a.val.1 b.val.2.1 x + rowSum a.val.2.1 b.val.2.2 x + rowSum a.val.2.2 b.val.1 x
      + rowSum a.val.1 b.val.2.2 x + rowSum a.val.2.1 b.val.1 x + rowSum a.val.2.2 b.val.2.1 x := by
    by_cases hx : U x ∧ ¬ allIn x
    · rw [bit_y hx]
      have hxna : x ≠ a := by
        intro r; subst r; exact hx.2 ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr (Or.inl rfl)), Or.inl (Or.inr (Or.inr rfl))⟩
      have hxnb : x ≠ b := by
        intro r; subst r; exact hx.2 ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
      have hhitA : ∃ i, has1 a i ∧ has1 x i := by
        apply Classical.byContradiction
        intro hno
        have he : (KG3 n).edge a x = true := by
          apply (edge3_iff a x).mpr
          refine ⟨fun h => hno ⟨a.val.1, Or.inl rfl, h⟩,
                  fun h => hno ⟨a.val.2.1, Or.inr (Or.inl rfl), h⟩,
                  fun h => hno ⟨a.val.2.2, Or.inr (Or.inr rfl), h⟩⟩
        exact hxnb ((hU a b x haU hbU hx.1 hab he).symm)
      have hhitB : ∃ j, has1 b j ∧ has1 x j := by
        apply Classical.byContradiction
        intro hno
        have he : (KG3 n).edge b x = true := by
          apply (edge3_iff b x).mpr
          refine ⟨fun h => hno ⟨b.val.1, Or.inl rfl, h⟩,
                  fun h => hno ⟨b.val.2.1, Or.inr (Or.inl rfl), h⟩,
                  fun h => hno ⟨b.val.2.2, Or.inr (Or.inr rfl), h⟩⟩
        have hba : (KG3 n).edge b a = true := ((KG3 n).symm b a).trans hab
        exact hxna ((hU b a x hbU haU hx.1 hba he).symm)
      have houtC : ∃ c, ¬ inAB a b c ∧ has1 x c := by
        apply Classical.byContradiction
        intro hno
        exact hx.2 ⟨Classical.byContradiction fun h => hno ⟨x.val.1, h, Or.inl rfl⟩,
                    Classical.byContradiction fun h => hno ⟨x.val.2.1, h, Or.inr (Or.inl rfl)⟩,
                    Classical.byContradiction fun h => hno ⟨x.val.2.2, h, Or.inr (Or.inr rfl)⟩⟩
      obtain ⟨i, hai, hxi⟩ := hhitA
      obtain ⟨j, hbj, hxj⟩ := hhitB
      obtain ⟨c, hco, hxc⟩ := houtC
      have h1 : 1 ≤ rowSum i j x := by
        have hge : bit (¬ inAB a b c ∧ U x ∧ has1 x i ∧ has1 x j ∧ has1 x c) ≤ rowSum i j x := by
          unfold rowSum
          rw [← delta c (fun c' => bit (¬ inAB a b c' ∧ U x ∧ has1 x i ∧ has1 x j ∧ has1 x c'))
                (List.nodup_finRange n) (List.mem_finRange c)]
          apply tle; intro c'
          by_cases heq : c' = c
          · rw [bit_y heq, Int.one_mul]; exact Int.le_refl _
          · rw [bit_n heq, Int.zero_mul]; have := b01 (¬ inAB a b c' ∧ U x ∧ has1 x i ∧ has1 x j ∧ has1 x c'); omega
        rw [bit_y ⟨hco, hx.1, hxi, hxj, hxc⟩] at hge
        exact hge
      have := hrow_nn a.val.1 b.val.1 x; have := hrow_nn a.val.2.1 b.val.2.1 x
      have := hrow_nn a.val.2.2 b.val.2.2 x; have := hrow_nn a.val.1 b.val.2.1 x
      have := hrow_nn a.val.2.1 b.val.2.2 x; have := hrow_nn a.val.2.2 b.val.1 x
      have := hrow_nn a.val.1 b.val.2.2 x; have := hrow_nn a.val.2.1 b.val.1 x
      have := hrow_nn a.val.2.2 b.val.2.1 x
      rcases hai with rfl | rfl | rfl <;> rcases hbj with rfl | rfl | rfl <;> omega
    · rw [bit_n hx]
      have := hrow_nn a.val.1 b.val.1 x; have := hrow_nn a.val.2.1 b.val.2.1 x
      have := hrow_nn a.val.2.2 b.val.2.2 x; have := hrow_nn a.val.1 b.val.2.1 x
      have := hrow_nn a.val.2.1 b.val.2.2 x; have := hrow_nn a.val.2.2 b.val.1 x
      have := hrow_nn a.val.1 b.val.2.2 x; have := hrow_nn a.val.2.1 b.val.1 x
      have := hrow_nn a.val.2.2 b.val.2.1 x
      omega
  have hout_sum : size (KG3 n) (fun x => U x ∧ ¬ allIn x) ≤
      (cellCard U a b a.val.1 b.val.1 + cellCard U a b a.val.2.1 b.val.2.1 + cellCard U a b a.val.2.2 b.val.2.2)
      + (cellCard U a b a.val.1 b.val.2.1 + cellCard U a b a.val.2.1 b.val.2.2 + cellCard U a b a.val.2.2 b.val.1)
      + (cellCard U a b a.val.1 b.val.2.2 + cellCard U a b a.val.2.1 b.val.1 + cellCard U a b a.val.2.2 b.val.2.1) := by
    have hle := tle (L := triples n) hout_le
    simp only [tadd] at hle
    have c00 := hcell_sum a.val.1 b.val.1 (Or.inl rfl) (Or.inl rfl)
    have c11 := hcell_sum a.val.2.1 b.val.2.1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    have c22 := hcell_sum a.val.2.2 b.val.2.2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    have c01 := hcell_sum a.val.1 b.val.2.1 (Or.inl rfl) (Or.inr (Or.inl rfl))
    have c12 := hcell_sum a.val.2.1 b.val.2.2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    have c20 := hcell_sum a.val.2.2 b.val.1 (Or.inr (Or.inr rfl)) (Or.inl rfl)
    have c02 := hcell_sum a.val.1 b.val.2.2 (Or.inl rfl) (Or.inr (Or.inr rfl))
    have c10 := hcell_sum a.val.2.1 b.val.1 (Or.inr (Or.inl rfl)) (Or.inl rfl)
    have c21 := hcell_sum a.val.2.2 b.val.2.1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    unfold size; change tot (triples n) (fun x => bit (U x ∧ ¬ allIn x)) ≤ _
    unfold rowSum at hle
    rw [c00, c11, c22, c01, c12, c20, c02, c10, c21] at hle
    omega
  have ha_ne := triple_ne a
  have hb_ne := triple_ne b
  have hm0 := matching_bound hn hU hab
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    ha_ne.1 ha_ne.2.1 ha_ne.2.2 hb_ne.1 hb_ne.2.1 hb_ne.2.2
  have hm1 := matching_bound hn hU hab
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    ha_ne.1 ha_ne.2.1 ha_ne.2.2 hb_ne.2.2 (Ne.symm hb_ne.1) (Ne.symm hb_ne.2.1)
  have hm2 := matching_bound hn hU hab
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
    ha_ne.1 ha_ne.2.1 ha_ne.2.2 (Ne.symm hb_ne.2.1) (Ne.symm hb_ne.2.2) hb_ne.1
  omega

/-- Elementary Delta <= 1 Erdos-Ko-Rado stability for 3-subsets: every 2-star-free U has |U| <= choose2(n-1) for n >= 10. -/
theorem delta1_bound (hn : 10 ≤ n) {U : Side (TripleV n)} (hU : DeltaLe1 U) :
    size (KG3 n) U ≤ choose2 (n - 1) := by
  by_cases hi : Independent3 U
  · exact ekr_three (by omega) hi
  · have hex : ∃ a b, U a ∧ U b ∧ (KG3 n).edge a b = true := by
      apply Classical.byContradiction
      intro hno
      exact hi fun x y hx hy he => hno ⟨x, y, hx, hy, he⟩
    obtain ⟨a, b, haU, hbU, hab⟩ := hex
    have h3n := delta1_non_indep_bound hn hU haU hbU hab
    have h2 := two_choose2 (n - 1)
    have hc1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    rw [hc1] at h2
    have hdiff : 2 * (choose2 (n - 1) - (3 * (n : Int) + 2)) =
        ((n : Int) - 10) * ((n : Int) + 1) + 8 := by grind
    have hnn : 0 ≤ ((n : Int) - 10) * ((n : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
    omega

theorem star2_hit_lower (hn : 10 ≤ n) :
    hitGE (KG3 n) (star2Eggs (KG3 n)) (choose3 (n - 1)) := by
  intro H hH
  have hd1 : DeltaLe1 (outside H) := by
    intro x y z hx hy hz hxy hxz
    apply Classical.byContradiction
    intro hyz
    obtain ⟨w, hw, hHw⟩ := hH _ ((star2_mem (KG3 n)).mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩)
    rcases hw with rfl | rfl | rfl
    · exact hx hHw
    · exact hy hHw
    · exact hz hHw
  have h := delta1_bound hn hd1
  rw [size_out] at h
  have ht := target_formula3 (n := n) (by omega)
  omega

theorem cover3_hits_star2 (i : Fin n) : Hits (star2Eggs (KG3 n)) (cover3 i) := by
  intro C hc
  obtain ⟨x, y, z, hxy, _, _, rfl⟩ := (star2_mem (KG3 n)).mp hc
  by_cases hx : has1 x i
  · refine ⟨y, Or.inr (Or.inl rfl), ?_⟩
    have hdisj := (edge3_iff x y).mp hxy
    unfold cover3
    rcases hx with rfl | rfl | rfl
    · exact hdisj.1
    · exact hdisj.2.1
    · exact hdisj.2.2
  · exact ⟨x, Or.inl rfl, hx⟩

theorem star2_hit_exact (hn : 10 ≤ n) :
    hitGE (KG3 n) (star2Eggs (KG3 n)) (choose3 (n - 1)) ∧
    ∃ H, Hits (star2Eggs (KG3 n)) H ∧ size (KG3 n) H = choose3 (n - 1) :=
  ⟨star2_hit_lower hn, cover3 ⟨0, by omega⟩, cover3_hits_star2 ⟨0, by omega⟩, cover3_size ⟨0, by omega⟩⟩

/-- Main breakthrough theorem: sn(KG(n, 3)) = dgon(KG(n, 3)) = choose3(n - 1) for every n >= 10. -/
theorem all_k3_from_10 (hn : 10 ≤ n) :
    sn (KG3 n) = choose3 (n - 1) ∧ dgon (KG3 n) = choose3 (n - 1) := by
  apply sandwich (KG3 n) _ (upper_winning3 (by omega))
  exact ⟨star2Eggs (KG3 n), star2_valid (KG3 n), star2_hit_lower hn, star2_cut_lower hn⟩

theorem ten : sn (KG3 10) = 84 ∧ dgon (KG3 10) = 84 := by
  have h := all_k3_from_10 (n := 10) (by decide)
  have hv : choose3 (10 - 1) = 84 := by decide
  rw [hv] at h; exact h

theorem eleven : sn (KG3 11) = 120 ∧ dgon (KG3 11) = 120 := by
  have h := all_k3_from_10 (n := 11) (by decide)
  have hv : choose3 (11 - 1) = 120 := by decide
  rw [hv] at h; exact h

theorem twelve : sn (KG3 12) = 165 ∧ dgon (KG3 12) = 165 := by
  have h := all_k3_from_10 (n := 12) (by decide)
  have hv : choose3 (12 - 1) = 165 := by decide
  rw [hv] at h; exact h

theorem thirteen : sn (KG3 13) = 220 ∧ dgon (KG3 13) = 220 := by
  have h := all_k3_from_10 (n := 13) (by decide)
  have hv : choose3 (13 - 1) = 220 := by decide
  rw [hv] at h; exact h

theorem fourteen : sn (KG3 14) = 286 ∧ dgon (KG3 14) = 286 := by
  have h := all_k3_from_10 (n := 14) (by decide)
  have hv : choose3 (14 - 1) = 286 := by decide
  rw [hv] at h; exact h

theorem fifteen : sn (KG3 15) = 364 ∧ dgon (KG3 15) = 364 := by
  have h := all_k3_from_10 (n := 15) (by decide)
  have hv : choose3 (15 - 1) = 364 := by decide
  rw [hv] at h; exact h

theorem triangle_cut_reg (G : Graph V) {d : Int} (hd : ∀ x, tot G.vs (adj G x) = d)
    {x y z : V} (hxy : G.edge x y = true) (hxz : G.edge x z = true) (hyz : G.edge y z = true) :
    cut G (fun w => w = x ∨ w = y ∨ w = z) = 3 * d - 6 := by
  have nxy : x ≠ y := by intro r; subst y; simp [G.loop] at hxy
  have nxz : x ≠ z := by intro r; subst z; simp [G.loop] at hxz
  have nyz : y ≠ z := by intro r; subst z; simp [G.loop] at hyz
  have hadd (w : V) : bit (w = x ∨ w = y ∨ w = z) = bit (w = x) + bit (w = y) + bit (w = z) := by
    by_cases e1 : w = x
    · subst e1; simp [nxy, nxz] <;> omega
    · by_cases e2 : w = y
      · subst e2; simp [e1, nyz] <;> omega
      · by_cases e3 : w = z
        · subst e3; simp [e1, e2] <;> omega
        · simp [e1, e2, e3] <;> omega
  unfold cut
  have hrow (u : V) :
      tot G.vs (fun v => bit (u = x ∨ u = y ∨ u = z) * adj G u v * bit (¬ (v = x ∨ v = y ∨ v = z))) =
      bit (u = x ∨ u = y ∨ u = z) * (d - adj G u x - adj G u y - adj G u z) := by
    have hpt (v : V) :
        bit (u = x ∨ u = y ∨ u = z) * adj G u v * bit (¬ (v = x ∨ v = y ∨ v = z)) =
        bit (u = x ∨ u = y ∨ u = z) *
          (adj G u v - bit (v = x) * adj G u v - bit (v = y) * adj G u v - bit (v = z) * adj G u v) := by
      rw [bit_neg, hadd v]; grind
    simp only [hpt, tscale, tsub, hd u, delta _ _ G.nodup (G.full _)]
  simp only [hrow]
  simp only [hadd, Int.add_mul, tadd, delta _ _ G.nodup (G.full _)]
  rw [adj_swap G y x, adj_swap G z x, adj_swap G z y]
  simp [adj, G.loop, hxy, hxz, hyz] <;> omega

/-- Sharpness falsifier: at n = 9, the uniform 2-star scramble has egg-cut <= 54 < 56 = choose3 8. -/
theorem star2_fails_at_9 :
    ∃ A : Side (TripleV 9), Splits (star2Eggs (KG3 9)) A ∧
      cut (KG3 9) A = 54 ∧ 54 < choose3 8 := by
  let t012 := mkT (n := 9) 0 1 2 (by decide) (by decide) (by decide)
  let t345 := mkT (n := 9) 3 4 5 (by decide) (by decide) (by decide)
  let t678 := mkT (n := 9) 6 7 8 (by decide) (by decide) (by decide)
  let u013 := mkT (n := 9) 0 1 3 (by decide) (by decide) (by decide)
  let u246 := mkT (n := 9) 2 4 6 (by decide) (by decide) (by decide)
  let u257 := mkT (n := 9) 2 5 7 (by decide) (by decide) (by decide)
  have h12 : (KG3 9).edge t012 t345 = true := by decide
  have h13 : (KG3 9).edge t012 t678 = true := by decide
  have h23 : (KG3 9).edge t345 t678 = true := by decide
  have n23 : t345 ≠ t678 := by decide
  have hu1 : (KG3 9).edge u013 u246 = true := by decide
  have hu2 : (KG3 9).edge u013 u257 = true := by decide
  have nu : u246 ≠ u257 := by decide
  let A : Side (TripleV 9) := fun w => w = t012 ∨ w = t345 ∨ w = t678
  have hcut : cut (KG3 9) A = 54 := by
    have h := triangle_cut_reg (KG3 9) (degree_formula3 (n := 9) (by decide)) h12 h13 h23
    have hv : 3 * choose3 (9 - 3) - 6 = 54 := by decide
    exact h.trans hv
  refine ⟨A, ⟨?_, ?_⟩, hcut, by decide⟩
  · exact ⟨A, (star2_mem (KG3 9)).mpr ⟨t012, t345, t678, h12, h13, n23, rfl⟩, fun _ h => h⟩
  · refine ⟨fun w => w = u013 ∨ w = u246 ∨ w = u257,
      (star2_mem (KG3 9)).mpr ⟨u013, u246, u257, hu1, hu2, nu, rfl⟩, ?_⟩
    intro w hw
    unfold outside A
    intro hA
    rcases hw with rfl | rfl | rfl <;> rcases hA with h | h | h <;> revert h <;> decide

/-- Reference falsifier: the Dirac degree criterion 2*d >= V of Ballinas et al. Thm 1.1 fails at n = 15. -/
theorem dirac_fails_at_15 : 2 * choose3 (15 - 3) < choose3 15 := by decide

end Kneser3
