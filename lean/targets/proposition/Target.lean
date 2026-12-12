import Mathlib

def wishpool_target_prop : Prop :=
  let reverseIndex {d : ℕ} (L : ℕ) (hL : L ≤ d) (i : Fin d) : Fin d :=
    if hi : i.val < L then ⟨L - 1 - i.val, by omega⟩ else i
  let reverseIndexInvolutive {d L : ℕ} (hL : L ≤ d) :
      Function.Involutive (reverseIndex L hL) := by
    intro i
    by_cases hi : i.val < L
    · have hj : L - 1 - i.val < L := by omega
      apply Fin.ext
      simp only [reverseIndex, dif_pos hi, dif_pos hj]
      omega
    · simp only [reverseIndex, dif_neg hi]
  let prefixReversal {d : ℕ} (L : ℕ) (hL : L ≤ d) : Equiv.Perm (Fin d) :=
    (reverseIndexInvolutive hL).toPerm (reverseIndex L hL)
  let generates (d m k : ℕ) (hm : m ≤ d) (hk : k ≤ d) : Prop :=
    Subgroup.closure {prefixReversal d le_rfl, prefixReversal m hm, prefixReversal k hk} = ⊤
  ∀ (n m k : ℕ) (_hk : 2 ≤ k) (hkm : k < m) (hmn : m < n),
    (n % 4 = 0 ∨ n % 4 = 1) →
    generates n m k (by omega) (by omega) →
    generates (n + 2) (m + 2) (k + 2) (by omega) (by omega)
