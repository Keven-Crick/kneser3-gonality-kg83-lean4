import KG83Minimum

namespace Kneser3.KG83

/-- Looplessness excludes the vertex itself from its neighbors inside the shore. -/
theorem cut_ge_size_mul_eleven_sub_size (H : Side (TripleV 8)) :
    size (KG3 8) H * (11 - size (KG3 8) H) ≤ cut (KG3 8) H := by
  let G := KG3 8
  let s := size G H
  have hrow (x : TripleV 8) (hx : H x) :
      tot G.vs (fun y => adj G x y * bit (H y)) ≤ s - 1 := by
    calc
      _ ≤ tot G.vs (fun y => bit (H y) - bit (y = x) * bit (H y)) := by
        apply tle
        intro y
        by_cases he : y = x
        · subst y
          simp [adj, G.loop, hx]
        · rcases adj01 G x y with ha | ha <;>
            rcases b01 (H y) with hb | hb <;> simp [he, ha, hb]
      _ = s - 1 := by
        rw [tsub, delta x (fun y => bit (H y)) G.nodup (G.full x), bit_y hx] <;> rfl
  have htwo : twoE G H ≤ (s - 1) * s := by
    calc
      twoE G H ≤ tot G.vs (fun x => (s - 1) * bit (H x)) := by
        unfold twoE
        apply tle
        intro x
        by_cases hx : H x
        · simpa only [bit_y hx, Int.one_mul, Int.mul_one] using hrow x hx
        · simp [hx, tzero]
      _ = (s - 1) * s := tscale G.vs (s - 1) (fun x => bit (H x))
  have hregular := cut_plus_twoE (n := 8) (by decide) H
  rw [show choose3 (8 - 3) = 10 by decide] at hregular
  change cut G H + twoE G H = 10 * s at hregular
  change s * (11 - s) ≤ cut G H
  rw [Int.sub_mul, Int.one_mul] at htwo
  rw [Int.mul_sub, Int.mul_comm s 11]
  omega

private theorem cut_le_inner_of_legal (E : Divisor (TripleV 8)) (H : Side (TripleV 8))
    (hlegal : Effective (fire (KG3 8) E (ones H))) :
    cut (KG3 8) H ≤ inner8 E (ones H) := by
  rw [← inner8_ones_lap]
  unfold inner8
  apply tle
  intro x
  have hx := hlegal x
  change 0 ≤ E x - lap (KG3 8) (ones H) x at hx
  rcases b01 (H x) with hb | hb <;> simp only [ones, hb, Int.one_mul, Int.zero_mul,
    Int.mul_one, Int.mul_zero] <;> omega

private theorem fire_add_ones (D f : Divisor (TripleV 8)) (H : Side (TripleV 8)) :
    fire (KG3 8) D (fun x => f x + ones H x) =
      fire (KG3 8) (fire (KG3 8) D f) (ones H) := by
  let G := KG3 8
  have hadd (x : TripleV 8) :
      lap G (fun y => f y + ones H y) x = lap G f x + lap G (ones H) x := by
    unfold lap
    rw [← tadd]
    apply teq
    intro y
    have h : f x + ones H x - (f y + ones H y) =
        (f x - f y) + (ones H x - ones H y) := by omega
    rw [h, Int.mul_add]
  funext x
  change D x - lap G (fun y => f y + ones H y) x =
    D x - lap G f x - lap G (ones H) x
  rw [hadd]
  omega

/-- An effective rank-one divisor of degree at most 34 has a representative from which
firing any shore of size one through four is illegal. The firing vector witnesses equivalence. -/
theorem exists_no_small_legal_firing (D : Divisor (TripleV 8))
    (hd : Effective D) (hr : RankOne (KG3 8) D) (hdeg : deg (KG3 8) D ≤ 34) :
    ∃ f : Divisor (TripleV 8),
      Effective (fire (KG3 8) D f) ∧
      deg (KG3 8) (fire (KG3 8) D f) = deg (KG3 8) D ∧
      RankOne (KG3 8) (fire (KG3 8) D f) ∧
      ∀ H : Side (TripleV 8), 0 < size (KG3 8) H → size (KG3 8) H ≤ 4 →
        ¬ Effective (fire (KG3 8) (fire (KG3 8) D f) (ones H)) := by
  obtain ⟨f, hf, hmin⟩ := energyMinimum D hd
  refine ⟨f, hf, conserve (KG3 8) D f, rank_move (KG3 8) D f hr, ?_⟩
  intro H hpos hsmall hlegal
  have hnext : Effective (fire (KG3 8) D (fun x => f x + ones H x)) := by
    rw [fire_add_ones]
    exact hlegal
  have hminimum := hmin (fun x => f x + ones H x) hnext
  have henergy := energy8_add_ones D f H
  have hflux := cut_le_inner_of_legal (fire (KG3 8) D f) H hlegal
  let s := size (KG3 8) H
  let d := deg (KG3 8) D
  change 0 < s at hpos
  change s ≤ 4 at hsmall
  change d ≤ 34 at hdeg
  change _ = 56 * cut (KG3 8) H - 112 * inner8 (fire (KG3 8) D f) (ones H) +
    2 * d * s at henergy
  have hcut := cut_ge_size_mul_eleven_sub_size H
  change s * (11 - s) ≤ cut (KG3 8) H at hcut
  have hcut7 : s * 7 ≤ s * (11 - s) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hpos)
  have hmass : d * s ≤ 34 * s :=
    Int.mul_le_mul_of_nonneg_right hdeg (Int.le_of_lt hpos)
  rw [Int.mul_comm s 7] at hcut7
  rw [Int.mul_assoc 2 d s] at henergy
  omega

end Kneser3.KG83
