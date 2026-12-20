import Target
import PrimeCirculant

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ d : ℕ, 2 ≤ d → (CompleteIncompatibility.Universal d ↔ d = 2 ∨ d = 3 ∨ d = 5)
  intro d hd
  constructor
  · intro hU
    by_contra! hsmall
    by_cases hp : d.Prime
    · have h7 : 7≤d := by
        by_contra! hlt
        interval_cases d <;> norm_num [Nat.prime_def_lt] at *
      exact CompleteIncompatibility.bad_large_prime d hp h7 hU
    · obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hd).mp hp
      have ha₂ : 2≤a := by
        by_contra! he
        have hc : a=0 ∨ a=1 := by omega
        rcases hc with rfl | rfl <;> simp_all
      have hb₂ : 2≤b := by
        by_contra! he
        have hc : b=0 ∨ b=1 := by omega
        rcases hc with rfl | rfl <;> simp_all
      exact CompleteIncompatibility.bad_composite_factorization d a b ha₂ hb₂ hab hU
  · rintro (rfl | rfl | rfl)
    · exact CompleteIncompatibility.universal_two
    · exact CompleteIncompatibility.universal_three
    · exact CompleteIncompatibility.universal_five
