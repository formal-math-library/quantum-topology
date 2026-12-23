import Canon.Other.Proofs.QuantumGroup.Tilting
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Extensions of modules with Weyl filtrations

Modules with Weyl filtrations, and modules with dual Weyl filtrations, are closed under extensions:
the chain of the submodule is followed by the preimage of the chain of the quotient. In particular
a product of two tilting modules is tilting.
-/

noncomputable section

namespace Submodule

variable {R M E N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
  [AddCommGroup N] [Module R N]

/-- An injective map does not change the quotient of two submodules. -/
def quotientMapEquivOfInjective (f : M →ₗ[R] E) (hf : Function.Injective f) (p p' : Submodule R M) :
    (↥(p'.map f) ⧸ (p.map f).submoduleOf (p'.map f)) ≃ₗ[R] ↥p' ⧸ p.submoduleOf p' :=
  (Quotient.equiv (p.submoduleOf p') ((p.map f).submoduleOf (p'.map f))
    (equivMapOfInjective f hf p') <| by
    rw [map_equiv_eq_comap_symm]
    ext ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hy
    have : (equivMapOfInjective f hf p').symm ⟨f x, mem_map_of_mem hx⟩ = ⟨x, hx⟩ := by
      rw [LinearEquiv.symm_apply_eq]; exact Subtype.ext rfl
    simp [submoduleOf, this, hf.eq_iff]).symm

/-- A surjective map does not change the quotient of the preimages of two submodules. -/
def quotientComapEquivOfSurjective (g : E →ₗ[R] N) (hg : Function.Surjective g)
    (p p' : Submodule R N) :
    (↥(p'.comap g) ⧸ (p.comap g).submoduleOf (p'.comap g)) ≃ₗ[R] ↥p' ⧸ p.submoduleOf p' :=
  let h : ↥(p'.comap g) →ₗ[R] ↥p' := (g.domRestrict _).codRestrict p' fun x => x.2
  (quotEquivOfEq _ (LinearMap.ker ((p.submoduleOf p').mkQ.comp h)) <| by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero]
    exact Iff.rfl).trans <|
    LinearMap.quotKerEquivOfSurjective _ <| (mkQ_surjective _).comp fun x => by
      obtain ⟨y, hy⟩ := hg x
      exact ⟨⟨y, by rw [mem_comap, hy]; exact x.2⟩, Subtype.ext hy⟩

/-- In a short exact sequence, chains of the two ends give a chain of the middle, first along the
submodule and then along the quotient. -/
lemma exists_chain_of_exact {f : M →ₗ[R] E} {g : E →ₗ[R] N} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) {m m' : ℕ}
    {S : Fin (m + 1) → Submodule R M} {T : Fin (m' + 1) → Submodule R N} (hS0 : S 0 = ⊥)
    (hS1 : S (Fin.last m) = ⊤) (hT0 : T 0 = ⊥) (hT1 : T (Fin.last m') = ⊤)
    (hS : ∀ j : Fin m, S j.castSucc ≤ S j.succ) (hT : ∀ j : Fin m', T j.castSucc ≤ T j.succ) :
    ∃ U : Fin (m + m' + 1) → Submodule R E,
      U 0 = ⊥ ∧ U (Fin.last (m + m')) = ⊤ ∧ ∀ j : Fin (m + m'), U j.castSucc ≤ U j.succ ∧
        ((∃ i : Fin m, Nonempty ((↥(U j.succ) ⧸ (U j.castSucc).submoduleOf (U j.succ))
          ≃ₗ[R] ↥(S i.succ) ⧸ (S i.castSucc).submoduleOf (S i.succ))) ∨
        ∃ i : Fin m', Nonempty ((↥(U j.succ) ⧸ (U j.castSucc).submoduleOf (U j.succ))
          ≃ₗ[R] ↥(T i.succ) ⧸ (T i.castSucc).submoduleOf (T i.succ))) := by
  let U : Fin (m + m' + 1) → Submodule R E := fun j =>
    if h : j.1 ≤ m then (S ⟨j.1, by omega⟩).map f else (T ⟨j.1 - m, by omega⟩).comap g
  have hUS : ∀ (j : Fin (m + m' + 1)) (i : Fin (m + 1)), j.1 = i.1 → U j = (S i).map f := by
    intro j i h
    simp only [U, dif_pos (h.trans_le (Nat.lt_succ_iff.1 i.2))]
    exact congrArg _ (congrArg S (Fin.ext h))
  have hUT : ∀ (j : Fin (m + m' + 1)) (i : Fin (m' + 1)), j.1 = m + i.1 → U j = (T i).comap g := by
    intro j i h
    rcases Nat.eq_zero_or_pos i.1 with hi | hi
    · rw [hUS j (Fin.last m) (by simp [h, hi]), hS1, show i = 0 from Fin.ext hi, hT0, map_top,
        comap_bot, hfg.linearMap_ker_eq]
    · simp only [U, dif_neg (show ¬ j.1 ≤ m by omega)]
      exact congrArg _ (congrArg T (Fin.ext (by simp; omega)))
  refine ⟨U, ?_, ?_, fun j => ?_⟩
  · rw [hUS 0 0 rfl, hS0, map_bot]
  · rw [hUT _ (Fin.last m') (by simp), hT1, comap_top]
  by_cases hj : j.1 < m
  · rw [hUS j.castSucc (⟨j, hj⟩ : Fin m).castSucc rfl, hUS j.succ (⟨j, hj⟩ : Fin m).succ rfl]
    exact ⟨map_mono (hS _), Or.inl ⟨_, ⟨quotientMapEquivOfInjective f hf _ _⟩⟩⟩
  · let i : Fin m' := ⟨j.1 - m, by omega⟩
    rw [hUT j.castSucc i.castSucc (by simp [i]; omega), hUT j.succ i.succ (by simp [i]; omega)]
    exact ⟨comap_mono (hT _), Or.inr ⟨_, ⟨quotientComapEquivOfSurjective g hg _ _⟩⟩⟩

end Submodule

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {U V W : Type*} [AddCommGroup U] [Module k U] [Module (LusztigSpecialisation D ζ) U]
  [IsScalarTower k (LusztigSpecialisation D ζ) U] [AddCommGroup V] [Module k V]
  [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
  [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]
  {f : U →ₗ[LusztigSpecialisation D ζ] V} {g : V →ₗ[LusztigSpecialisation D ζ] W}

omit [Module k U] [IsScalarTower k (LusztigSpecialisation D ζ) U] [Module k V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [Module k W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] in
/-- An extension of modules with Weyl filtrations has a Weyl filtration. -/
lemma HasWeylFiltration.of_exact (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hU : HasWeylFiltration D ζ U) (hW : HasWeylFiltration D ζ W) :
    HasWeylFiltration D ζ V := by
  obtain ⟨m, S, hS0, hS1, hS⟩ := hU
  obtain ⟨m', T, hT0, hT1, hT⟩ := hW
  obtain ⟨C, hC0, hC1, hC⟩ := Submodule.exists_chain_of_exact hf hg hfg hS0 hS1 hT0 hT1
    (fun j => (hS j).1) fun j => (hT j).1
  refine ⟨_, C, hC0, hC1, fun j => ⟨(hC j).1, ?_⟩⟩
  rcases (hC j).2 with ⟨i, ⟨e⟩⟩ | ⟨i, ⟨e⟩⟩
  · obtain ⟨n, ⟨d⟩⟩ := (hS i).2
    exact ⟨n, ⟨e.trans d⟩⟩
  · obtain ⟨n, ⟨d⟩⟩ := (hT i).2
    exact ⟨n, ⟨e.trans d⟩⟩

/-- An extension of modules with dual Weyl filtrations has a dual Weyl filtration. -/
lemma HasDualWeylFiltration.of_exact (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hU : HasDualWeylFiltration D ζ U)
    (hW : HasDualWeylFiltration D ζ W) : HasDualWeylFiltration D ζ V := by
  obtain ⟨m, S, hS0, hS1, hS⟩ := hU
  obtain ⟨m', T, hT0, hT1, hT⟩ := hW
  obtain ⟨C, hC0, hC1, hC⟩ := Submodule.exists_chain_of_exact hf hg hfg hS0 hS1 hT0 hT1
    (fun j => (hS j).1) fun j => (hT j).1
  refine ⟨_, C, hC0, hC1, fun j => ⟨(hC j).1, ?_⟩⟩
  rcases (hC j).2 with ⟨i, ⟨e⟩⟩ | ⟨i, ⟨e⟩⟩
  · obtain ⟨n, d, hd⟩ := (hS i).2
    exact ⟨n, (e.restrictScalars k).trans d, fun a x w => by simp [hd]⟩
  · obtain ⟨n, d, hd⟩ := (hT i).2
    exact ⟨n, (e.restrictScalars k).trans d, fun a x w => by simp [hd]⟩

/-- A product of tilting modules is tilting. -/
lemma IsTilting.prod (hU : IsTilting D ζ U) (hW : IsTilting D ζ W) : IsTilting D ζ (U × W) :=
  ⟨.of_exact LinearMap.inl_injective LinearMap.snd_surjective .inl_snd hU.1 hW.1,
    .of_exact LinearMap.inl_injective LinearMap.snd_surjective .inl_snd hU.2 hW.2⟩

end Canon.LusztigSpecialisation
