import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ((∀ a b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      (∀ i j : Fin d,
        ‖(@Inner.inner ℂ (EuclideanSpace ℂ (Fin d)) _ (a i) (b j))‖ =
          (1 : ℝ) / Real.sqrt (d : ℝ)) →
      ∀ S T : Finset (Fin d), S.card + T.card ≤ d →
        Submodule.span ℂ (a '' (↑S : Set (Fin d))) ⊓
          Submodule.span ℂ (b '' (↑T : Set (Fin d))) = ⊥) ↔
      (d = 2 ∨ d = 3 ∨ d = 5))
