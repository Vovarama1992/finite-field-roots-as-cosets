module

import Mathlib

/-!
# Lean Portfolio -/

variable (K : Type) [Field K] [Fintype K] [DecidableEq K]
variable (r : Nat)
variable (hp : Nat.Prime r)
variable (m : Nat)
variable (hr : r ∣ Fintype.card K - 1)
variable (a : K) (nonzero : a ≠ 0)
variable (f : Polynomial K)
noncomputable def pol := Polynomial.X ^ (r : Nat) - Polynomial.C a
include hp hr nonzero in

theorem ro : Finset.card (Multiset.toFinset (Polynomial.roots (pol K r a))) = r ∨
Finset.card (Multiset.toFinset (Polynomial.roots (pol K r a))) = 0 := by
    rw [or_iff_not_imp_right]
    intro morezero
    rw [← ne_eq] at morezero
    rw [Finset.card_ne_zero] at morezero
    obtain ⟨unit⟩ := morezero
    rename_i root
    rw [← Fintype.card_units K] at hr
    let : Fact (Nat.Prime r) := ⟨hp⟩
    let gr := exists_prime_orderOf_dvd_card r hr
    obtain ⟨g, proofg⟩ := gr
    let center := Subgroup.zpowers g
    let orderproof := Fintype.card_zpowers (x := g)
    rw [proofg] at orderproof
    let poly := pol K r a
    have poly_ne : poly ≠ 0 := by
        apply ne_of_apply_ne (fun p : Polynomial K => p.coeff 0)
        rw [Polynomial.coeff_zero]
        simp [poly, pol, Ne.symm hp.ne_zero]
        apply nonzero
    have every : ∀ x : center, (x.val.val * unit) ∈ poly.roots.toFinset := by
        intro x
        let lag := pow_card_eq_one (x := x)
        rw [orderproof] at lag
        rw [Multiset.mem_toFinset]
        rw [Polynomial.mem_roots]
        simp only [Polynomial.IsRoot, poly, pol,
          Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        rw [mul_pow]
        let lagk : x.val.val ^ r = (1 : K) := by
            simpa using congrArg (fun z : center => z.val.val) lag
        rw [lagk]
        rw [Multiset.mem_toFinset] at root
        rw [Polynomial.mem_roots] at root
        simp only [Polynomial.IsRoot, poly, pol,
          Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at root
        rw [root]
        apply one_mul
        apply poly_ne
        apply poly_ne
    -- Подготовка к доказательству инъективности:
    -- необходимо установить, что unit ≠ 0.
    have unit_ne : unit ≠ 0 := by
       have unit_pow : unit ^ r = a := by
         refine (Polynomial.mem_nthRoots ?_).mp ?_
         exact Nat.pos_of_neZero r
         let duplicate := Multiset.mem_toFinset.1 root
         apply duplicate
       by_contra h
       rw [h] at unit_pow
       have zero_power : (0 : K) ^ r = 0 := by
           apply zero_pow
           apply Nat.Prime.ne_zero hp
       rw [unit_pow] at zero_power
       apply nonzero
       rw [zero_power]
      -- go to prove injectivity
    have different : ∀ x y : center, x.val.val * unit = y.val.val * unit -> x = y := by
         intro x y h
         apply IsUnit.mul_right_cancel at h
         apply Units.val_injective  at h
         apply Subtype.val_injective at h
         apply h
         apply IsUnit.mk0
         apply unit_ne

    have lower : r <= (pol K r a).roots.toFinset.card := by
         let f : center -> poly.roots.toFinset := fun x => ⟨x.val.val * unit, every x⟩
         let inj_fact : Function.Injective f := by
            intro x y h
            let fx := (f x).val
            let fy := (f y).val
            apply different
            apply congrArg Subtype.val h
         have fact := Fintype.card_le_of_injective f inj_fact
         rw [orderproof] at fact
         have finset_eq := Fintype.card_coe (pol K r a).roots.toFinset
         rw [finset_eq] at fact
         apply fact

    have higher : r >= (pol K r a).roots.toFinset.card := by
         let protohigher := Polynomial.card_roots' poly
         let rpow : poly.natDegree = r := Polynomial.natDegree_X_pow_sub_C (n := r) a
         rw [rpow] at protohigher
         let inter := Multiset.toFinset_card_le poly.roots
         let trans := le_trans inter protohigher
         have polypol : poly = (pol K r a) := by rfl
         rw [polypol] at trans
         exact trans
    apply le_antisymm higher lower
