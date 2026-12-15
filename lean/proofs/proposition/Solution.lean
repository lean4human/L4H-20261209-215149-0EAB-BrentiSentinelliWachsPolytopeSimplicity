-- trureturing-ref: 75fd571d10770117a214a76ba8ed108326592247
import Target
import D5.S3.Combinatorics.Permutation.Wachs.Simplicity

private def WachsBridge.adjacentValues {m n : ℕ} (h : 2 * m = n)
    (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin m,
    let a : Fin n := ⟨2 * j.val, by have := j.isLt; omega⟩
    let b : Fin n := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    |((p.symm a).val : ℤ) - ((p.symm b).val : ℤ)| = 1

private theorem WachsBridge.distance {a b : ℕ} (hne : a ≠ b) :
    |(a : ℤ) - (b : ℤ)| = 1 ↔ Nat.dist a b ≤ 1 := by
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
  unfold Nat.dist
  omega

private theorem WachsBridge.sameTest {m : ℕ} (p : Equiv.Perm (Fin (m * 2))) :
    WachsBridge.adjacentValues (Nat.mul_comm 2 m) p ↔ WachsOrdinaryProduct.IsWachs p := by
  unfold WachsBridge.adjacentValues WachsOrdinaryProduct.IsWachs
  apply forall_congr'
  intro j
  let a : Fin (m * 2) := WachsOrdinaryProduct.pairIndex m (j, 0)
  let b : Fin (m * 2) := WachsOrdinaryProduct.pairIndex m (j, 1)
  have ha : a = ⟨2 * j.val, by have := j.isLt; omega⟩ := by
    apply Fin.ext
    simp [a]
  have hb : b = ⟨2 * j.val + 1, by have := j.isLt; omega⟩ := by
    apply Fin.ext
    simp [b, Nat.add_comm]
  have hne : (p.symm a).val ≠ (p.symm b).val := by
    intro heq
    have he := p.symm.injective (Fin.ext heq)
    have hv := congrArg Fin.val he
    rw [ha, hb] at hv
    simp at hv
  dsimp only
  rw [← ha, ← hb]
  exact WachsBridge.distance hne

private def WachsBridge.statement (m n : ℕ) (h : 2 * m = n) : Prop :=
  let P := convexHull ℝ {x | ∃ p : Equiv.Perm (Fin n), WachsBridge.adjacentValues h p ∧
    x = (fun i => ((p i).val : ℝ) + 1)}
  ∀ v ∈ Set.extremePoints ℝ P,
    ({F | Convex ℝ F ∧ IsExtreme ℝ P F ∧
      Module.finrank ℝ (affineSpan ℝ F).direction = 1 ∧ v ∈ F} : Set (Set (Fin n → ℝ))).encard =
      (Module.finrank ℝ (affineSpan ℝ P).direction : ℕ∞)

private theorem WachsBridge.sameHull (m : ℕ) :
    convexHull ℝ {x | ∃ p : Equiv.Perm (Fin (m * 2)),
      WachsBridge.adjacentValues (Nat.mul_comm 2 m) p ∧ x = (fun i => ((p i).val : ℝ) + 1)} =
    WachsOrdinaryProduct.polytope m := by
  unfold WachsOrdinaryProduct.polytope
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, WachsOrdinaryProduct.generators, WachsBridge.sameTest]
  exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

private theorem WachsBridge.encard {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Set E) (v : E) [Finite (WachsOrbitSimplicity.EdgeAt P v)] :
    ({F | Convex ℝ F ∧ IsExtreme ℝ P F ∧
      Module.finrank ℝ (affineSpan ℝ F).direction = 1 ∧ v ∈ F} : Set (Set E)).encard =
      (Nat.card (WachsOrbitSimplicity.EdgeAt P v) : ℕ∞) := by
  let equiv :
      {F : Set E // Convex ℝ F ∧ IsExtreme ℝ P F ∧
        Module.finrank ℝ (affineSpan ℝ F).direction = 1 ∧ v ∈ F} ≃
      WachsOrbitSimplicity.EdgeAt P v :=
    { toFun := fun ⟨F, hconv, hface, hdim, hv⟩ => ⟨F, hv, hconv, hface, hdim⟩
      invFun := fun ⟨F, hv, hconv, hface, hdim⟩ => ⟨F, hconv, hface, hdim, hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (ENat.card_congr equiv).trans (ENat.card_eq_coe_natCard _)

private theorem WachsBridge.original (m : ℕ) (hm : 0 < m) :
    WachsBridge.statement m (m * 2) (Nat.mul_comm 2 m) := by
  unfold WachsBridge.statement
  dsimp only
  rw [WachsBridge.sameHull]
  intro v hv
  obtain ⟨hfinite, hcard⟩ := (WachsJointEndpoint.ordinary_original m hm).2.2.2.1 v hv
  let _ := hfinite
  rw [WachsBridge.encard, hcard]

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  change WachsBridge.statement m (2 * m) rfl
  have transfer (n : ℕ) (h : m * 2 = n) :
      WachsBridge.statement m n ((Nat.mul_comm 2 m).trans h) := by
    subst n
    exact WachsBridge.original m hm
  exact transfer _ (Nat.mul_comm m 2)
