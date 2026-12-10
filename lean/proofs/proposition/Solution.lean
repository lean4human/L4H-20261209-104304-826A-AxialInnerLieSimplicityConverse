-- trureturing-ref: 535a61d9363636db5c5fc9d172ae6101e76f057a
import Target
import D5.S3.QuadraticForms.AxialInnerLieConverseRefutation
import Mathlib.Tactic.NormNum

/-- The rational Jordan-half case is an instance of the universal converse. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.QuadraticForms.AxialInnerLieConverseRefutation.result
  intro A _ _ _ L X hcomm haxes hgen hlie
  let labels : Set ℚ := {1, 0, 1 / 2}
  let fusion (r s : ℚ) : Set ℚ :=
    if r = 1 then
      if s = 0 then ∅ else {s}
    else if s = 1 then
      if r = 0 then ∅ else {r}
    else if r = 0 then {s}
    else if s = 0 then {r}
    else {1, 0}
  have half_ne_zero : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have half_ne_one : (1 / 2 : ℚ) ≠ 1 := by norm_num
  have hclosed : ∀ r ∈ labels, ∀ s ∈ labels, fusion r s ⊆ labels := by
    intro r hr s hs
    simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
      simp [labels, fusion, Set.insert_subset_iff]
  have haxis : ∀ a ∈ X, axialConverseIsAxis L labels fusion a := by
    intro a ha
    obtain ⟨hne, hid, hline, hsum, h11, h10, h1h, h00, h0h, hhh⟩ := haxes a ha
    change (Module.End.eigenspace (L a) 1 ⊔ Module.End.eigenspace (L a) 0) ⊔
      Module.End.eigenspace (L a) (1 / 2) = ⊤ at hsum
    refine ⟨hne, hid, hline, ?_, ?_⟩
    · simpa only [axialConverseEigenspaceSum, labels, Set.image_insert_eq, Set.image_singleton,
        sSup_insert, sSup_singleton, sup_assoc] using hsum
    · intro r hr s hs x hx y hy
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
      -- Keep the fusion goals in the eigenspace form used by the upstream rules.
      all_goals
        simp only [fusion, eq_self, one_ne_zero, zero_ne_one, half_ne_zero, half_ne_one,
          ite_true, ite_false, axialConverseEigenspaceSum, Set.image_empty,
          Set.image_singleton, Set.image_insert_eq, sSup_empty, sSup_singleton, sSup_insert,
          Submodule.mem_bot]
      · exact h11 x hx y hy
      · exact h10 x hx y hy
      · exact h1h x hx y hy
      · rw [hcomm x y]
        exact h10 y hy x hx
      · exact h00 x hx y hy
      · exact h0h x hx y hy
      · rw [hcomm x y]
        exact h1h y hy x hx
      · rw [hcomm x y]
        exact h0h y hy x hx
      · exact hhh x hx y hy
  exact h ℚ A L labels fusion X (by simp [labels]) hclosed hcomm haxis hgen hlie
