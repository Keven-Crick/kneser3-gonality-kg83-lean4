import KG83RootAction

namespace Kneser3.KG83

private abbrev Vertex := TripleV 8

private def rootVertices : List Vertex :=
  [t8 3 4 5, t8 0 1 2, t8 3 4 6]

private def neither : List Vertex :=
  [t8 0 5 6, t8 1 5 6, t8 2 5 6]

private def both : List Vertex :=
  [t8 0 3 4, t8 1 3 4, t8 2 3 4]

private def cycleA : List Vertex :=
  [t8 0 3 5, t8 1 3 5, t8 2 3 5, t8 0 4 6, t8 1 4 6, t8 2 4 6]

private def cycleB : List Vertex :=
  [t8 0 3 6, t8 1 3 6, t8 2 3 6, t8 0 4 5, t8 1 4 5, t8 2 4 5]

private def fifth : List Vertex :=
  [t8 0 3 7, t8 1 3 7, t8 2 3 7, t8 0 4 7, t8 1 4 7, t8 2 4 7]

private def pairs : List Vertex :=
  [t8 0 1 3, t8 0 2 3, t8 1 2 3, t8 0 1 4, t8 0 2 4, t8 1 2 4]

private def outsideCycles : List Vertex := fifth ++ pairs
private def one : List Vertex := cycleA ++ (cycleB ++ outsideCycles)
private def neighbors : List Vertex := both ++ outsideCycles
private def candidates : List Vertex := neither ++ (both ++ one)

private abbrev meetsPath (x : Vertex) : Prop :=
  disj3 (t8 3 4 5) x = false ∧ disj3 (t8 0 1 2) x = false ∧
    disj3 (t8 3 4 6) x = false

private def weight (x y : Vertex) : Int := if disj3 x y = true then 1 else 0
private def degree (xs : List Vertex) (x : Vertex) : Int := tot xs (weight x)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem covers :
    T8.all (fun x => decide (x ∈ rootVertices ∨ (meetsPath x → x ∈ candidates))) =
      true := by
  decide +kernel

private theorem oneNodup : one.Nodup := by decide +kernel
private theorem neitherNodup : neither.Nodup := by decide +kernel
private theorem neighborsNodup : neighbors.Nodup := by decide +kernel
private theorem bothPairsNodup : (both ++ pairs).Nodup := by decide +kernel

private theorem degreeSum : tot one (degree one) = 108 := by decide +kernel
private theorem degreeCap :
    one.all (fun x => decide (degree one x ≤ 5)) = true := by decide +kernel
private theorem pairsDegree :
    pairs.all (fun x => decide (degree one x = 3)) = true := by decide +kernel
private theorem neitherDegrees :
    neither.all (fun x => decide (degree neighbors x = 8 ∧
      degree (both ++ pairs) x = 4)) = true := by decide +kernel
private theorem reverseCap :
    neighbors.all (fun y => decide (degree neither y ≤ 2)) = true := by decide +kernel
private theorem doubleCount :
    neither.all (fun z => decide
      (tot neighbors (fun y => max 0 (degree neither y - weight y z - 1)) = 3)) =
      true := by decide +kernel

private def cycleCertificate (cycle : List Vertex) : Bool :=
  outsideCycles.all (fun y =>
    decide ((y :: cycle).Nodup) &&
      cycle.any (fun x => decide (degree (y :: cycle) x = 3)))

private theorem cycleACert : cycleCertificate cycleA = true := by decide +kernel
private theorem cycleBCert : cycleCertificate cycleB = true := by decide +kernel

private theorem totAppend (xs ys : List Vertex) (f : Vertex → Int) :
    tot (xs ++ ys) f = tot xs f + tot ys f := by
  simp [tot, List.sum_append]

private noncomputable def count (xs : List Vertex) (P : Vertex → Prop) : Int :=
  tot xs (fun x => bit (P x))

private theorem countAppend (xs ys : List Vertex) (P : Vertex → Prop) :
    count (xs ++ ys) P = count xs P + count ys P :=
  totAppend xs ys _

private theorem countBounds (xs : List Vertex) (P : Vertex → Prop) :
    0 ≤ count xs P ∧ count xs P ≤ (xs.length : Int) := by
  constructor
  · exact tpos (fun x => by rcases b01 (P x) with h | h <;> omega)
  · rw [← tone]
    exact tle (fun x => by rcases b01 (P x) with h | h <;> omega)

private theorem countCompl (xs : List Vertex) (P : Vertex → Prop) :
    count xs P + count xs (fun x => ¬ P x) = (xs.length : Int) := by
  unfold count
  rw [← tadd, ← tone]
  apply teq
  intro x
  rw [bit_neg]
  omega

private theorem countZero (xs : List Vertex) (P : Vertex → Prop)
    (h : ∀ x ∈ xs, ¬ P x) : count xs P = 0 := by
  apply Int.le_antisymm _ (countBounds xs P).1
  unfold count
  rw [← tzero xs]
  exact tleM (fun x hx => by simp [h x hx])

private theorem fullOfMissingZero {xs : List Vertex} {U : Side Vertex}
    (h : count xs (fun x => ¬ U x) = 0) : ∀ x ∈ xs, U x := by
  classical
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hh : tot xs (fun _ => 0) < count xs (fun x => ¬ U x) := by
    apply tlt
    · intro y _
      dsimp only
      rcases b01 (¬ U y) with hy | hy <;> omega
    · exact ⟨x, hx, by simp [hn]⟩
  rw [tzero, h] at hh
  omega

private theorem countFilter (xs : List Vertex) (P : Vertex → Prop) [DecidablePred P] :
    count xs P = ((xs.filter (fun x => decide (P x))).length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold count at ih ⊢
    rw [tcons]
    by_cases h : P x <;> simp [List.filter_cons, h, ← ih, Int.add_comm]

private theorem weightSymm (x y : Vertex) : weight x y = weight y x := by
  unfold weight
  rw [show disj3 x y = disj3 y x from (KG3 8).symm x y]

private theorem weightNonneg (x y : Vertex) : 0 ≤ weight x y := by
  unfold weight
  split <;> omega

private theorem weightLeOne (x y : Vertex) : weight x y ≤ 1 := by
  unfold weight
  split <;> omega

private noncomputable def chosenDegree (U : Side Vertex) (xs : List Vertex) (x : Vertex) : Int :=
  tot xs (fun y => weight x y * bit (U y))

private noncomputable def missingDegree (U : Side Vertex) (xs : List Vertex) (x : Vertex) : Int :=
  tot xs (fun y => weight x y * bit (¬ U y))

private theorem degreeSplit (U : Side Vertex) (xs : List Vertex) (x : Vertex) :
    degree xs x = chosenDegree U xs x + missingDegree U xs x := by
  unfold degree chosenDegree missingDegree
  rw [← tadd]
  apply teq
  intro y
  by_cases hy : U y <;> simp [hy]

private theorem missingBound (U : Side Vertex) (xs : List Vertex) (x : Vertex) :
    missingDegree U xs x ≤ count xs (fun y => ¬ U y) := by
  apply tle
  intro y
  by_cases hy : U y
  · simp [hy]
  · simpa [hy] using weightLeOne x y

private theorem chosenCap (U : Side Vertex) (deg2 : MaxDegreeTwo U)
    {xs : List Vertex} (hn : xs.Nodup) {x : Vertex} (hx : U x) :
    chosenDegree U xs x ≤ 2 := by
  classical
  let P : Vertex → Prop := fun y => U y ∧ disj3 x y = true
  let ys := xs.filter (fun y => decide (P y))
  have he : chosenDegree U xs x = (ys.length : Int) := by
    change chosenDegree U xs x = ((xs.filter (fun y => decide (P y))).length : Int)
    rw [← countFilter xs P]
    apply teq
    intro y
    by_cases hu : U y <;> by_cases he : disj3 x y = true <;>
      simp [P, weight, hu, he]
  have hnodup : ys.Nodup := List.Sublist.nodup List.filter_sublist hn
  have member : ∀ y ∈ ys, P y := fun y hy =>
    decide_eq_true_eq.mp (List.mem_filter.mp hy).2
  rw [he]
  cases hys : ys with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest =>
      cases rest with
      | nil => simp
      | cons c rest =>
        rw [hys] at hnodup member
        have ha := member a (by simp)
        have hb := member b (by simp)
        have hc := member c (by simp)
        obtain ⟨han, htail⟩ := List.nodup_cons.mp hnodup
        obtain ⟨hbn, _⟩ := List.nodup_cons.mp htail
        exact False.elim (deg2 ⟨hx, ha.1, ha.2⟩ ⟨hx, hb.1, hb.2⟩
          ⟨hx, hc.1, hc.2⟩ (fun e => han (by simp [e]))
          (fun e => han (by simp [e])) (fun e => hbn (by simp [e])))

private theorem sizeBound (U : Side Vertex)
    (path : Root3 U (t8 3 4 5) (t8 0 1 2) (t8 3 4 6)) :
    size (KG3 8) U ≤ 3 + count candidates U := by
  classical
  obtain ⟨_, _, _, _, _, _, isolated⟩ := path
  have hsubset : ∀ x, U x → x ∈ rootVertices ++ candidates := by
    intro x hx
    have hc := decide_eq_true_eq.mp (List.all_eq_true.mp covers x (T8_full x))
    apply List.mem_append.mpr
    rcases hc with hr | hm
    · exact Or.inl hr
    · by_cases hr : x ∈ rootVertices
      · exact Or.inl hr
      · have hne : ∀ r ∈ rootVertices, r ≠ x :=
          fun r hmem e => hr (e ▸ hmem)
        exact Or.inr (hm (isolated x hx (hne _ (by simp [rootVertices]))
          (hne _ (by simp [rootVertices])) (hne _ (by simp [rootVertices]))))
  let all := rootVertices ++ candidates
  have hn : (rootVertices ++ candidates).Nodup := by decide +kernel
  have h : count T8 U ≤ count all U := by
    calc
      count T8 U ≤ tot T8 (fun x => tot all (fun y => bit (y = x) * bit (U y))) := by
        apply tle
        intro x
        by_cases hx : U x
        · rw [delta x (fun y => bit (U y)) hn (hsubset x hx)] <;> exact Int.le_refl _
        · rw [bit_n hx]
          apply tpos
          intro y
          by_cases he : y = x <;> by_cases hy : U y <;> simp [he, hy, hx]
      _ = count all U := by
        rw [Kneser3.swap]
        apply teq
        intro y
        rw [tright]
        have he : tot T8 (fun x => bit (y = x)) = 1 := by
          calc
            _ = tot T8 (fun x => bit (x = y)) := teq (fun x => bit_iff eq_comm)
            _ = 1 := single y T8_nodup (T8_full y)
        rw [he, Int.one_mul]
  change count T8 U ≤ count (rootVertices ++ candidates) U at h
  rw [countAppend] at h
  have hr : count rootVertices U ≤ 3 := (countBounds rootVertices U).2
  unfold size
  rw [vs_eq]
  change count T8 U ≤ _
  omega

private theorem weightedLoss (U : Side Vertex) :
    tot one (fun x => degree one x * bit (¬ U x)) ≤
      5 * count one (fun x => ¬ U x) - 2 * count pairs (fun x => ¬ U x) := by
  have hpart (xs : List Vertex) (b : Int)
      (hd : ∀ x ∈ xs, degree one x ≤ b) :
      tot xs (fun x => degree one x * bit (¬ U x)) ≤ b * count xs (fun x => ¬ U x) := by
    unfold count
    rw [← tscale]
    apply tleM
    intro x hx
    by_cases hu : U x
    · simp [hu]
    · simpa [hu] using hd x hx
  have hc : ∀ x ∈ one, degree one x ≤ 5 :=
    fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp degreeCap x hx)
  have h₁ := hpart (cycleA ++ (cycleB ++ fifth)) 5 (fun x hx =>
    hc x (by simpa only [one, outsideCycles, List.mem_append, or_assoc] using
      (show x ∈ (cycleA ++ (cycleB ++ fifth)) ++ pairs from List.mem_append.mpr (Or.inl hx))))
  have h₂ := hpart pairs 3 (fun x hx => by
    have hh := decide_eq_true_eq.mp (List.all_eq_true.mp pairsDegree x hx)
    omega)
  let rest := cycleA ++ (cycleB ++ fifth)
  have he : one = rest ++ pairs := by
    simp [one, outsideCycles, rest, List.append_assoc]
  have hw := (congrArg (fun xs => tot xs (fun x => degree one x * bit (¬ U x))) he).trans
    (totAppend rest pairs _)
  have hc' := (congrArg (fun xs => count xs (fun x => ¬ U x)) he).trans
    (countAppend rest pairs _)
  rw [hw, hc']
  change tot rest _ ≤ 5 * count rest _ at h₁
  omega

private theorem oneBound (U : Side Vertex) (deg2 : MaxDegreeTwo U) :
    108 ≤ 2 * count one U + 2 *
      (5 * count one (fun x => ¬ U x) - 2 * count pairs (fun x => ¬ U x)) := by
  let loss := tot one (fun x => degree one x * bit (¬ U x))
  have transpose : tot one (missingDegree U one) = loss := by
    unfold missingDegree loss
    rw [Kneser3.swap]
    apply teq
    intro y
    unfold degree
    rw [← tright]
    apply teq
    intro x
    rw [weightSymm x y]
  have h : tot one (degree one) ≤ tot one (fun x =>
      2 * bit (U x) + degree one x * bit (¬ U x) + missingDegree U one x) := by
    apply tleM
    intro x _
    by_cases hx : U x
    · have hcap := chosenCap U deg2 oneNodup hx
      have hs := degreeSplit U one x
      simp [hx]
      omega
    · have hm : 0 ≤ missingDegree U one x := by
        apply tpos
        intro y
        by_cases hy : U y
        · simp [hy]
        · simpa [hy] using weightNonneg x y
      simp only [bit_n hx, bit_y hx, Int.mul_zero, Int.mul_one, Int.zero_add]
      omega
  rw [degreeSum, tadd, tadd, tscale, transpose] at h
  have hl := weightedLoss U
  change 108 ≤ 2 * count one U + loss + loss at h
  change loss ≤ _ at hl
  omega

private theorem pairOmissions (U : Side Vertex) (deg2 : MaxDegreeTwo U)
    (hboth : count both (fun x => ¬ U x) = 0)
    (z : Vertex) (hz : z ∈ neither) (hu : U z) :
    2 ≤ count pairs (fun x => ¬ U x) := by
  have hd := (decide_eq_true_eq.mp (List.all_eq_true.mp neitherDegrees z hz)).2
  have hc := chosenCap U deg2 bothPairsNodup hu
  have hs := degreeSplit U (both ++ pairs) z
  have hm := missingBound U (both ++ pairs) z
  rw [countAppend, hboth] at hm
  omega

private theorem cycleOmission (U : Side Vertex) (deg2 : MaxDegreeTwo U)
    {cycle : List Vertex} (cert : cycleCertificate cycle = true)
    (hlarge : 20 ≤ count candidates U) :
    1 ≤ count cycle (fun x => ¬ U x) := by
  classical
  apply Classical.byContradiction; intro hn
  have hm := (countBounds cycle (fun x => ¬ U x)).1
  have hfull := fullOfMissingZero (show count cycle (fun x => ¬ U x) = 0 by omega)
  unfold cycleCertificate at cert
  have hz : count outsideCycles U = 0 := by
    apply countZero
    intro y hy huy
    have hc := List.all_eq_true.mp cert y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨x, hx, hd⟩ := List.any_eq_true.mp hc.2
    have hcap := chosenCap U deg2 hc.1 (hfull x hx)
    have he : chosenDegree U (y :: cycle) x = degree (y :: cycle) x := by
      unfold chosenDegree degree
      apply Int.le_antisymm <;> (
        apply tleM
        intro z hz
        have hu : U z := by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact huy
          · exact hfull z hz
        simp [hu])
    rw [he, decide_eq_true_eq.mp hd] at hcap
    omega
  have h₁ : count cycleA U ≤ 6 := (countBounds cycleA U).2
  have h₂ : count cycleB U ≤ 6 := (countBounds cycleB U).2
  have h₃ : count both U ≤ 3 := (countBounds both U).2
  have h₄ : count neither U ≤ 3 := (countBounds neither U).2
  simp only [candidates, one, countAppend, hz] at hlarge
  omega

private theorem incidenceDemand (U : Side Vertex) (deg2 : MaxDegreeTwo U) :
    6 * count neither U ≤ tot neighbors
      (fun y => chosenDegree U neither y * bit (¬ U y)) := by
  have h : 6 * count neither U ≤
      tot neither (fun z => missingDegree U neighbors z * bit (U z)) := by
    unfold count
    rw [← tscale]
    apply tleM
    intro z hz
    by_cases hu : U z
    · have hd := (decide_eq_true_eq.mp (List.all_eq_true.mp neitherDegrees z hz)).1
      have hc := chosenCap U deg2 neighborsNodup hu
      have hs := degreeSplit U neighbors z
      simp only [bit_y hu, Int.mul_one]
      omega
    · simp [hu]
  have e : tot neither (fun z => missingDegree U neighbors z * bit (U z)) =
      tot neighbors (fun y => chosenDegree U neither y * bit (¬ U y)) := by
    unfold missingDegree chosenDegree
    simp only [← tright]
    rw [Kneser3.swap]
    apply teq
    intro y
    apply teq
    intro z
    rw [weightSymm z y]
    ac_rfl
  rwa [e] at h

private theorem chosenReverseCap (U : Side Vertex) {y : Vertex} (hy : y ∈ neighbors) :
    chosenDegree U neither y ≤ 2 := by
  apply Int.le_trans _ (decide_eq_true_eq.mp (List.all_eq_true.mp reverseCap y hy))
  apply tle
  intro z
  by_cases hu : U z
  · simp [hu]
  · simpa [hu] using weightNonneg y z

private theorem incidenceCap (U : Side Vertex) :
    tot neighbors (fun y => chosenDegree U neither y * bit (¬ U y)) ≤
      2 * count neighbors (fun y => ¬ U y) := by
  unfold count
  rw [← tscale]
  apply tleM
  intro y hy
  by_cases hu : U y
  · simp [hu]
  · simpa [hu] using chosenReverseCap U hy

private theorem incidenceCapWithOmission (U : Side Vertex)
    {z : Vertex} (hz : z ∈ neither) (hu : ¬ U z) :
    tot neighbors (fun y => chosenDegree U neither y * bit (¬ U y)) ≤
      count neighbors (fun y => ¬ U y) + 3 := by
  let excess := fun y => max 0 (degree neither y - weight y z - 1)
  have hex : tot neighbors excess = 3 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp doubleCount z hz)
  unfold count
  rw [← hex, ← tadd]
  apply tle
  intro y
  have hdrop : chosenDegree U neither y + weight y z ≤ degree neither y := by
    unfold chosenDegree degree
    rw [← delta z (weight y) neitherNodup hz, ← tadd]
    apply tle
    intro w
    by_cases he : w = z
    · subst w
      simp [hu]
    · by_cases hw : U w
      · simp [he, hw]
      · simpa [he, hw] using weightNonneg y w
  have hmax : degree neither y - weight y z - 1 ≤ excess y := Int.le_max_right _ _
  have hzero : 0 ≤ excess y := Int.le_max_left _ _
  by_cases hy : U y
  · simpa [hy] using hzero
  · simp only [bit_y hy, Int.mul_one]
    omega

/-- An isolated path whose leaves meet in two points forces side size at most 22
using only the induced maximum-degree-two bound. -/
theorem twoOverlap (U : Side (TripleV 8)) (deg2 : MaxDegreeTwo U)
    (path : Root3 U (t8 3 4 5) (t8 0 1 2) (t8 3 4 6)) : size (KG3 8) U ≤ 22 := by
  classical
  apply Classical.byContradiction; intro hn
  have hs := sizeBound U path
  have hlarge : 20 ≤ count candidates U := by omega
  have hparts : 20 ≤ count neither U + (count both U + count one U) := by
    simpa only [candidates, countAppend] using hlarge
  have hm₀ := (countBounds neither U).1
  have hm₃ : count neither U ≤ 3 := (countBounds neither U).2
  have hb₃ : count both U ≤ 3 := (countBounds both U).2
  have hb : count both U + count both (fun x => ¬ U x) = 3 := countCompl both U
  have hh : count one U + count one (fun x => ¬ U x) = 24 := countCompl one U
  by_cases hm : count neither U ≤ 1
  · have hedge := oneBound U deg2
    have hp := (countBounds pairs (fun x => ¬ U x)).1
    have h₁ : count neither U = 1 := by omega
    have h₂ : count both (fun x => ¬ U x) = 0 := by omega
    obtain ⟨z, hz, hu⟩ := exists_of_tot_bit_pos (L := neither) (P := U)
      (show 0 < count neither U by omega)
    have := pairOmissions U deg2 h₂ z hz hu
    omega
  · have hA := cycleOmission U deg2 cycleACert hlarge
    have hB := cycleOmission U deg2 cycleBCert hlarge
    have htotal : count candidates U + count candidates (fun x => ¬ U x) = 30 :=
      countCompl candidates U
    have hpartition : count candidates (fun x => ¬ U x) =
        count neither (fun x => ¬ U x) + count neighbors (fun x => ¬ U x) +
        count cycleA (fun x => ¬ U x) + count cycleB (fun x => ¬ U x) := by
      simp only [candidates, neighbors, one, countAppend]
      omega
    have hneither : count neither U + count neither (fun x => ¬ U x) = 3 :=
      countCompl neither U
    have hd := incidenceDemand U deg2
    by_cases htwo : count neither U = 2
    · obtain ⟨z, hz, hu⟩ := exists_of_tot_bit_pos (L := neither) (P := fun x => ¬ U x)
        (show 0 < count neither (fun x => ¬ U x) by omega)
      have := incidenceCapWithOmission U hz hu
      omega
    · have := incidenceCap U
      omega

#print axioms twoOverlap

end Kneser3.KG83
