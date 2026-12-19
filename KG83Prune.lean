import KG83RootAction

namespace Kneser3.KG83

private abbrev Vertex := TripleV 8

private structure Claw where
  center : Vertex
  first : Vertex
  second : Vertex
  third : Vertex
  firstEdge : (KG3 8).edge center first = true
  secondEdge : (KG3 8).edge center second = true
  thirdEdge : (KG3 8).edge center third = true
  firstSecond : first ≠ second
  firstThird : first ≠ third
  secondThird : second ≠ third

private def clawAt (candidates : List Vertex) (a : Vertex) : Option Claw :=
  match candidates.filter ((KG3 8).edge a) with
  | b :: c :: d :: _ =>
    if h : (KG3 8).edge a b = true ∧ (KG3 8).edge a c = true ∧
        (KG3 8).edge a d = true ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
      some ⟨a, b, c, d, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2⟩
    else none
  | _ => none

private def findClaw (candidates : List Vertex) : List Vertex → Option Claw
  | [] => none
  | a :: rest =>
    match clawAt candidates a with
    | some claw => some claw
    | none => findClaw candidates rest

private def without (xs : List Vertex) (a : Vertex) : List Vertex :=
  xs.filter (fun x => decide (x ≠ a))

private theorem subset_without {U : Side Vertex} {xs : List Vertex} {a : Vertex}
    (hin : ∀ x, U x → x ∈ xs) (ha : ¬ U a) :
    ∀ x, U x → x ∈ without xs a := by
  intro x hx
  have hne : x ≠ a := fun e => ha (e ▸ hx)
  exact List.mem_filter.mpr ⟨hin x hx, by simp [hne]⟩

private theorem without_length_lt {xs : List Vertex} {a : Vertex} (ha : a ∈ xs) :
    (without xs a).length < xs.length := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases h : x = a
    · have hle : (without xs a).length ≤ xs.length := List.Sublist.length_le List.filter_sublist
      simpa [without, h] using Nat.lt_succ_of_le hle
    · have ht : a ∈ xs := by simpa [List.mem_cons, Ne.symm h] using ha
      simpa [without, h] using Nat.succ_lt_succ (ih ht)

private theorem length_le_of_nodup_of_subset {xs ys : List Vertex}
    (hnd : xs.Nodup) (hin : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hp := List.pairwise_cons.mp hnd
    have ha : a ∈ ys := hin a (by simp)
    have htail : ∀ x ∈ xs, x ∈ without ys a := by
      intro x hx
      have hne : x ≠ a := Ne.symm (hp.1 x hx)
      exact List.mem_filter.mpr ⟨hin x (List.mem_cons_of_mem _ hx), by simp [hne]⟩
    have hle := ih hp.2 htail
    have hlt := without_length_lt ha
    simp only [List.length_cons]
    omega

private theorem tot_indicator_eq_length (U : Side Vertex) [DecidablePred U]
    (xs : List Vertex) :
    tot xs (fun x => if U x then 1 else 0) =
      ((xs.filter (fun x => decide (U x))).length : Int) := by
  unfold tot
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : U x <;> simp [List.filter_cons, hx, ih] <;> omega

private theorem size_le_length {U : Side Vertex} {xs : List Vertex}
    (hin : ∀ x, U x → x ∈ xs) : size (KG3 8) U ≤ (xs.length : Int) := by
  classical
  rw [size_dec U, tot_indicator_eq_length U]
  have hsub : (T8.filter (fun x => decide (U x))).Sublist T8 := List.filter_sublist
  have hle := length_le_of_nodup_of_subset (hsub.nodup T8_nodup)
    (ys := xs) (fun x hx => hin x (decide_eq_true_eq.mp (List.mem_filter.mp hx).2))
  omega

private def prune (k : Nat) : Nat → List Vertex → Bool
  | 0, xs => decide (xs.length < k)
  | fuel + 1, xs =>
    if xs.length < k then true
    else
      match findClaw xs xs with
      | none => false
      | some claw =>
        prune k fuel (without xs claw.center) &&
          (prune k fuel (without xs claw.first) &&
            (prune k fuel (without xs claw.second) &&
              prune k fuel (without xs claw.third)))

private theorem prune_sound (k fuel : Nat) (xs : List Vertex) {U : Side Vertex}
    (hdegree : MaxDegreeTwo U) (hin : ∀ x, U x → x ∈ xs)
    (h : prune k fuel xs = true) : size (KG3 8) U < (k : Int) := by
  induction fuel generalizing xs with
  | zero =>
    have hlen : xs.length < k := by simpa only [prune, decide_eq_true_eq] using h
    have hsize := size_le_length hin
    omega
  | succ fuel ih =>
    by_cases hlen : xs.length < k
    · have hsize := size_le_length hin
      omega
    · cases hc : findClaw xs xs with
      | none => simp [prune, hlen, hc] at h
      | some claw =>
        simp only [prune, if_neg hlen, hc, Bool.and_eq_true] at h
        by_cases ha : U claw.center
        · by_cases hb : U claw.first
          · by_cases hc' : U claw.second
            · by_cases hd : U claw.third
              · exact (hdegree ⟨ha, hb, claw.firstEdge⟩ ⟨ha, hc', claw.secondEdge⟩
                  ⟨ha, hd, claw.thirdEdge⟩ claw.firstSecond claw.firstThird
                  claw.secondThird).elim
              · exact ih _ (subset_without hin hd) h.2.2.2
            · exact ih _ (subset_without hin hc') h.2.2.1
          · exact ih _ (subset_without hin hb) h.2.1
        · exact ih _ (subset_without hin ha) h.1

/-- Certify that the candidates contain no side of size at least `k` and maximum
degree at most two. A false result gives no certificate. -/
def pruneMaxDegreeTwo (candidates : List (TripleV 8)) (k : Nat) : Bool :=
  let xs := T8.filter (fun x => decide (x ∈ candidates))
  prune k (xs.length + 1 - k) xs

/-- A successful certificate bounds every included side of maximum degree two. -/
theorem pruneMaxDegreeTwo_sound {candidates : List (TripleV 8)} {k : Nat}
    {U : Side (TripleV 8)} (h : pruneMaxDegreeTwo candidates k = true)
    (hdegree : MaxDegreeTwo U) (hin : ∀ x, U x → x ∈ candidates) :
    size (KG3 8) U < (k : Int) := by
  unfold pruneMaxDegreeTwo at h
  refine prune_sound k _ (T8.filter (fun x => decide (x ∈ candidates))) hdegree ?_ h
  intro x hx
  exact List.mem_filter.mpr ⟨T8_full x, decide_eq_true_eq.mpr (hin x hx)⟩

end Kneser3.KG83
