import KG83

namespace Kneser3.KG83

private theorem memCount (x : TripleV 8) :
    tot (List.finRange 8) (fun i => bit (has1 x i)) = 3 := by
  let a := x.val.1
  let b := x.val.2.1
  let c := x.val.2.2
  have hab : a < b := x.property.1
  have hbc : b < c := x.property.2
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have hbc' : b ≠ c := by omega
  have split : tot (List.finRange 8) (fun i => bit (has1 x i)) =
      tot (List.finRange 8) (fun i => (bit (i = a) + bit (i = b)) + bit (i = c)) := by
    apply teq
    intro i
    change bit (i = a ∨ i = b ∨ i = c) = (bit (i = a) + bit (i = b)) + bit (i = c)
    by_cases ha : i = a
    · subst i
      simp [hab', hac']
    · by_cases hb : i = b
      · subst i
        simp [ha, hbc']
      · by_cases hc : i = c
        · subst i; simp [ha, hb]
        · simp [ha, hb, hc]
  rw [split, tadd, tadd,
    single a (List.nodup_finRange 8) (List.mem_finRange a),
    single b (List.nodup_finRange 8) (List.mem_finRange b),
    single c (List.nodup_finRange 8) (List.mem_finRange c)] <;> decide

private theorem disjointMem {x y : TripleV 8} {i : Fin 8}
    (h : (KG3 8).edge x y = true) (hx : has1 x i) (hy : has1 y i) : False := by
  change disj3 x y = true at h
  simp only [disj3, decide_eq_true_eq] at h
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    first | exact h₁ (hx.symm.trans hy) | exact h₂ (hx.symm.trans hy) |
      exact h₃ (hx.symm.trans hy) | exact h₄ (hx.symm.trans hy) |
      exact h₅ (hx.symm.trans hy) | exact h₆ (hx.symm.trans hy) |
      exact h₇ (hx.symm.trans hy) | exact h₈ (hx.symm.trans hy) |
      exact h₉ (hx.symm.trans hy)

private theorem noTriangle (x y z : TripleV 8)
    (hxy : (KG3 8).edge x y = true) (hxz : (KG3 8).edge x z = true)
    (hyz : (KG3 8).edge y z = true) : False := by
  have cap : tot (List.finRange 8)
      (fun i => (bit (has1 x i) + bit (has1 y i)) + bit (has1 z i)) ≤
      tot (List.finRange 8) (fun _ => 1) := by
    apply tle
    intro i
    by_cases hx : has1 x i
    · have hy : ¬ has1 y i := fun hy => disjointMem hxy hx hy
      have hz : ¬ has1 z i := fun hz => disjointMem hxz hx hz
      simp [hx, hy, hz]
    · by_cases hy : has1 y i
      · have hz : ¬ has1 z i := fun hz => disjointMem hyz hy hz
        simp [hx, hy, hz]
      · by_cases hz : has1 z i <;> simp [hx, hy, hz]
  rw [tadd, tadd, memCount x, memCount y, memCount z, tone] at cap
  have hlen : (List.finRange 8).length = 8 := by decide
  omega

private theorem degreeSquare (k : Int) : 5 * k - 6 ≤ k * k := by
  have hp : 0 ≤ (k - 2) * (k - 3) := by
    by_cases h : k ≤ 2
    · have hn := Int.mul_nonneg (show 0 ≤ -(k - 2) by omega)
        (show 0 ≤ -(k - 3) by omega)
      simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hn
    · exact Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm k 3, Int.mul_comm k 2] at hp
  omega

/-- A five-vertex shore of KG(8,3) induces at most six edges. -/
theorem fiveMantel (A : Side (TripleV 8)) (h : size (KG3 8) A = 5) :
    twoE (KG3 8) A ≤ 12 := by
  let G := KG3 8
  let w (x y : TripleV 8) := bit (A x) * adj G x y * bit (A y)
  let d (x : TripleV 8) := tot G.vs (w x)
  change tot G.vs d ≤ 12
  have hwSym (x y : TripleV 8) : w x y = w y x := by
    simp only [w, adj, G.symm x y]
    ac_rfl
  have hdeg (x y : TripleV 8) (hxy : G.edge x y = true) : d x + d y ≤ 5 := by
    rw [← h]
    change tot G.vs (w x) + tot G.vs (w y) ≤ tot G.vs (fun z => bit (A z))
    rw [← tadd]
    apply tle
    intro z
    by_cases hz : A z
    · by_cases hxz : G.edge x z = true
      · have hyz : G.edge y z ≠ true := fun he => noTriangle x y z hxy hxz he
        have hb := b01 (A x)
        have ex : adj G x z = 1 := by unfold adj; rw [ite_eq_left hxz]
        have ey : adj G y z = 0 := by unfold adj; rw [ite_eq_right hyz]
        simp only [w, ex, ey, bit_y hz, Int.mul_one, Int.mul_zero, Int.add_zero]
        omega
      · by_cases hyz : G.edge y z = true
        · have hb := b01 (A y)
          have ex : adj G x z = 0 := by unfold adj; rw [ite_eq_right hxz]
          have ey : adj G y z = 1 := by unfold adj; rw [ite_eq_left hyz]
          simp only [w, ex, ey, bit_y hz, Int.mul_one, Int.mul_zero, Int.zero_add]
          omega
        · simp [w, adj, hxz, hyz, hz]
    · simp [w, hz]

  have hlocal : tot G.vs (fun x => 5 * d x - 6 * bit (A x)) ≤
      tot G.vs (fun x => d x * d x) := by
    apply tle
    intro x
    by_cases hx : A x
    · simpa only [bit_y hx, Int.mul_one] using degreeSquare (d x)
    · have hd : d x = 0 := by simp [d, w, hx, tzero]
      simp [hd, hx]
  have hscaled : tot G.vs (fun x => 5 * d x - 6 * bit (A x)) =
      5 * tot G.vs d - 6 * size G A := by
    simp only [size, tsub, tscale]
  rw [hscaled] at hlocal

  have hleft : tot G.vs (fun x => tot G.vs (fun y => w x y * d x)) =
      tot G.vs (fun x => d x * d x) := by
    apply teq
    intro x
    exact tright G.vs (w x) (d x)
  have hright : tot G.vs (fun x => tot G.vs (fun y => w x y * d y)) =
      tot G.vs (fun x => d x * d x) := by
    rw [swap, ← hleft]
    apply teq
    intro x
    apply teq
    intro y
    rw [hwSym y x]
  have hupper : tot G.vs (fun x => tot G.vs (fun y => w x y * (d x + d y))) ≤
      tot G.vs (fun x => tot G.vs (fun y => 5 * w x y)) := by
    apply tle
    intro x
    apply tle
    intro y
    by_cases he : G.edge x y = true
    · rw [Int.mul_comm 5 (w x y)]
      apply mul_le_mul_nonneg_left
      · have hn (z : TripleV 8) : 0 ≤ bit (A z) := by
          rcases b01 (A z) with hb | hb <;> rw [hb] <;> decide
        simpa [w, adj, he] using Int.mul_nonneg (hn x) (hn y)
      · exact hdeg x y he
    · simp [w, adj, he]
  simp only [Int.mul_add, tadd, hleft, hright, tscale] at hupper
  have hs : size G A = 5 := h
  change _ ≤ 5 * tot G.vs d at hupper
  omega

end Kneser3.KG83
