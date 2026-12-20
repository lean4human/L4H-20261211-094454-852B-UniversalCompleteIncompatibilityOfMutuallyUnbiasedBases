import SupportsAndMinors

open scoped ComplexConjugate BigOperators
namespace CompleteIncompatibility

lemma add_char_norm {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma add_char_conj {N : ℕ} [NeZero N] (x : ZMod N) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hz : ZMod.stdAddChar x * conj (ZMod.stdAddChar x) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm,add_char_norm,one_pow,Complex.ofReal_one]
  have h : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar x ≠ 0 := by
    intro h
    simp [h] at hz
  exact mul_left_cancel₀ hne (hz.trans h.symm)

lemma finEquiv_eq_cast (d : ℕ) [NeZero d] (i : Fin d) :
    ZMod.finEquiv d i = (i : ZMod d) := by
  apply ZMod.val_injective d
  rw [ZMod.val_natCast_of_lt i.isLt]
  cases d with
  | zero => exact Fin.elim0 i
  | succ n => rfl

noncomputable def fourierTable (d : ℕ) [NeZero d] : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ZMod.stdAddChar ((i : ZMod d) * (j : ZMod d))

lemma fourier_column_gram (d : ℕ) [NeZero d] (j k : Fin d) :
    (∑ i, conj (fourierTable d i j) * fourierTable d i k) =
      if j=k then (d:ℂ) else 0 := by
  have hχ (i : Fin d) : conj (fourierTable d i j) * fourierTable d i k =
        ZMod.stdAddChar (((k : ZMod d) - (j : ZMod d)) * (i : ZMod d)) := by
    unfold fourierTable
    rw [add_char_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hχ]
  have hsum := Equiv.sum_comp (ZMod.finEquiv d).toEquiv
    (fun i : ZMod d => ZMod.stdAddChar (((k : ZMod d) - (j : ZMod d)) * i))
  have hs (i : Fin d) :
      (ZMod.finEquiv d).toEquiv i = (i : ZMod d) := finEquiv_eq_cast d i
  simp_rw [hs] at hsum
  rw [hsum]
  by_cases hj : j=k
  · subst k
    simp
  · have ht : (k : ZMod d) - (j : ZMod d) ≠ 0 := by
      intro hh
      have he : (ZMod.finEquiv d) k = (ZMod.finEquiv d) j := by
        simpa only [finEquiv_eq_cast] using sub_eq_zero.mp hh
      exact hj ((ZMod.finEquiv d).injective he).symm
    rw [if_neg hj]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d ht)

theorem bad_composite_factorization (d a b : ℕ) (ha : 2≤a) (hb : 2≤b)
    (hd : a*b=d) : ¬ Universal d := by
  have haD : a<d := by nlinarith
  have hbD : b<d := by nlinarith
  have hd4 : 4≤d := by nlinarith
  let : NeZero d := ⟨by omega⟩
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨a,haD⟩
  let k : Fin d := ⟨0, by omega⟩
  let l : Fin d := ⟨b,hbD⟩
  have hij : i≠j := by
    intro e
    have h := congrArg Fin.val e
    change 0=a at h
    omega
  have hkl : k≠l := by
    intro e
    have h := congrArg Fin.val e
    change 0=b at h
    omega
  apply bad_hadamard hd4 (fourierTable d) (fourier_column_gram d)
    (fun s t => add_char_norm _) i j k l hij hkl
  have hprod : (j : ZMod d) * (l : ZMod d) = 0 := by
    change ((a : ℕ) : ZMod d) * ((b : ℕ) : ZMod d) = 0
    rw [← Nat.cast_mul,hd,ZMod.natCast_self]
  simp [fourierTable,i,k,hprod]

end CompleteIncompatibility
