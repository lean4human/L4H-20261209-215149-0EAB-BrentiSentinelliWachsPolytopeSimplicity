import Mathlib

/-- Window values are one-based and Fin indices are zero-based. -/
def BrentiSentinelliWachs.IsWachs {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Prop :=
  ∀ j : Fin m,
    let a : Fin (2 * m) := ⟨2 * j.val, by
      have hj := j.isLt
      omega⟩
    let b : Fin (2 * m) := ⟨2 * j.val + 1, by
      have hj := j.isLt
      omega⟩
    |((σ.symm a).val : ℤ) - ((σ.symm b).val : ℤ)| = 1

/-- The convex hull of the real windows of ordinary Wachs permutations of size 2m. -/
noncomputable def BrentiSentinelliWachs.hull (m : ℕ) : Set (Fin (2 * m) → ℝ) :=
  convexHull ℝ {x | ∃ σ : Equiv.Perm (Fin (2 * m)),
    BrentiSentinelliWachs.IsWachs (m := m) σ ∧ x = (fun i => ((σ i).val : ℝ) + 1)}

/-- Edges are one-dimensional convex faces, counted as sets of points. -/
def BrentiSentinelliWachs.incidentEdges {m : ℕ} (P : Set (Fin (2 * m) → ℝ))
    (v : Fin (2 * m) → ℝ) : Set (Set (Fin (2 * m) → ℝ)) :=
  {F | Convex ℝ F ∧ IsExtreme ℝ P F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 1 ∧ v ∈ F}

/-- Brenti–Sentinelli, arXiv:2212.04932v1, Conjecture 6.3. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 0 < m →
    let P := BrentiSentinelliWachs.hull m
    ∀ v ∈ Set.extremePoints ℝ P,
      (BrentiSentinelliWachs.incidentEdges (m := m) P v).encard =
        (Module.finrank ℝ (affineSpan ℝ P).direction : ℕ∞)
