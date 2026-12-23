import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.Commutative
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.ExternalProduct
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.GroupIsomorphism
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SimpleFactor
import Canon.StatementNotions.AmpleGeneratorProduct

/-!
# Tests for products of ample generators

* For a connected group with simple Lie algebra the products are the ample generators, and without
  connectedness there are none. That a simple group has an ample generator is a theorem.
* For two simple groups the tensor product of the inverse images of ample generators is a product.
* For a commutative group there is a product only if the group is trivial, the structure sheaf.
-/

noncomputable section

namespace StatementNotions.AmpleGeneratorProductSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry MonObj
open ClassicalLanglands AlgebraicGeometry.SchemeTorsor StackModule LanglandsTheory.BunPicard

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

/-- A product of ample generators is a line bundle. -/
theorem isLineBundle {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {L : StackModule (Bun.toBase (C := C) (G := G))} (hL : IsProductOfAmpleGenerators L) :
    L.IsLineBundle := by
  obtain ⟨r, A, _, _, _, p, _, N, -, h, ⟨e⟩⟩ := hL
  refine isLineBundle_of_iso e (isLineBundle_foldr_tensor _ fun M hM => ?_)
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hM
  exact (h i).2.2.1.pullbackAlong _ rfl

section Simple

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  (hA : LieAlgebra.IsSimple k (HopfAlgebra.PointDerivation k A)) {L : StackModule (Bun.toBase
    (C := C) (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))))}

include hA

/-- **For a group with simple Lie algebra** the products are the ample generators if the group is
connected, so there is one factor; otherwise there are none. -/
theorem isProductOfAmpleGenerators_iff_of_isSimple :
    IsProductOfAmpleGenerators L ↔ IsDomain A ∧ IsAmpleGenerator Bun.IsSemistable L := by
  refine ⟨?_, fun ⟨_, hL⟩ => ?_⟩
  · rintro ⟨r, S, _, _, _, p, _, N, ⟨hp⟩, hS, ⟨e⟩⟩
    obtain ⟨rfl, h⟩ := eq_one_and_isIso_of_isSimple hA (fun i => (hS i).2.1) hp
    have := (hS 0).1
    have := h 0
    obtain ⟨π, -⟩ := exists_bialgEquiv (p 0)
    obtain ⟨e'⟩ := nonempty_externalProduct_iso p (hS 0).2.2.1
    exact ⟨π.symm.toMulEquiv.isDomain, (hS 0).2.2.of_iso_pullbackAlong (p 0) (e ≪≫ e')⟩
  · let G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))
    let N : StackModule (Bun.toBase (C := C) (G := G)) :=
      L.pullbackAlong (inducedBundle C (𝟙 G)) rfl
    have hN : IsAmpleGenerator Bun.IsSemistable N := hL.of_iso_pullbackAlong (𝟙 G) (Iso.refl _)
    obtain ⟨e⟩ := nonempty_externalProduct_iso (A := fun _ => A) (fun _ => 𝟙 G)
      (N := fun _ => N) hN.1
    obtain ⟨e'⟩ := nonempty_pullbackAlong_comp_iso (Category.id_comp (𝟙 G)) hL.1
    exact ⟨1, fun _ => A, _, _, fun _ => inferInstance, fun _ => 𝟙 G, _, fun _ => N,
      ⟨Fan.IsLimit.mk _ (fun s => s.proj 0)
        (fun s i => (Category.comp_id _).trans (congrArg s.proj (Subsingleton.elim 0 i)))
        fun s m hm => (Category.comp_id m).symm.trans (hm 0)⟩,
      fun _ => ⟨inferInstance, hA, hN⟩, ⟨(e ≪≫ e').symm⟩⟩

/-- **For a product of two simple groups** the ample generators of the factors have a product: the
tensor product of their inverse images along the projections. -/
theorem isProductOfAmpleGenerators_tensor [IsDomain A] (hL : IsAmpleGenerator Bun.IsSemistable L)
    {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
    (hA' : LieAlgebra.IsSimple k (HopfAlgebra.PointDerivation k A')) {L' : StackModule (Bun.toBase
      (C := C) (G := (Spec (CommRingCat.of A')).asOver (Spec (CommRingCat.of k))))}
    (hL' : IsAmpleGenerator Bun.IsSemistable L') : IsProductOfAmpleGenerators
      ((L.pullbackAlong (π' := Bun.toBase) (inducedBundle C (fst _ _)) rfl).tensor
        (L'.pullbackAlong (π' := Bun.toBase) (inducedBundle C (snd _ _)) rfl)) := by
  let c : ∀ i, CommRing (![A, A'] i) := fun | 0 => ‹CommRing A› | 1 => ‹CommRing A'›
  let h : ∀ i, HopfAlgebra k (![A, A'] i) := fun | 0 => ‹HopfAlgebra k A› | 1 => ‹HopfAlgebra k A'›
  have f : ∀ i, Algebra.FiniteType k (![A, A'] i) := fun
    | 0 => ‹Algebra.FiniteType k A› | 1 => ‹Algebra.FiniteType k A'›
  let G (i) := (Spec (CommRingCat.of (![A, A'] i))).asOver (Spec (CommRingCat.of k))
  let p : ∀ i, G 0 ⊗ G 1 ⟶ G i := fun | 0 => fst _ _ | 1 => snd _ _
  have hp : ∀ i, IsMonHom (p i) := fun
    | 0 => inferInstanceAs (IsMonHom (fst (G 0) (G 1)))
    | 1 => inferInstanceAs (IsMonHom (snd (G 0) (G 1)))
  let N : ∀ i, StackModule (Bun.toBase (C := C) (G := G i)) := fun | 0 => L | 1 => L'
  refine ⟨2, ![A, A'], c, h, f, p, hp, N, ⟨?_⟩,
    fun | 0 => ⟨‹_›, hA, hL⟩ | 1 => ⟨‹_›, hA', hL'⟩, ?_⟩
  · exact Fan.IsLimit.mk _ (fun s => lift (s.proj 0) (s.proj 1))
      (fun s => fun | 0 => lift_fst _ _ | 1 => lift_snd _ _) fun s m hm =>
        CartesianMonoidalCategory.hom_ext _ _ ((hm 0).trans (lift_fst _ _).symm)
          ((hm 1).trans (lift_snd _ _).symm)
  · obtain ⟨e⟩ := nonempty_externalProduct_iso (fun i => p i.succ) (N := fun i => N i.succ) hL'.1
    exact ⟨tensorIsoOfIso (Iso.refl _) e.symm ≪≫ eqToIso (externalProduct_succ (r := 1) p N).symm⟩

end Simple

/-- **Commutative groups:** a module on the stack of their bundles is a product only if the group is
trivial, and then it is the structure sheaf. -/
theorem isProductOfAmpleGenerators_iff_of_isCommMonObj {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] [IsCommMonObj G] (L : StackModule (Bun.toBase (C := C) (G := G))) :
    IsProductOfAmpleGenerators L ↔ IsIso (toUnit G) ∧
      Nonempty (L ≅ StackModule.const _ (Scheme.Modules.structureModule _)) := by
  refine ⟨?_, fun ⟨hG, hL⟩ => ⟨0, finZeroElim, finZeroElim, finZeroElim, finZeroElim, finZeroElim,
    finZeroElim, finZeroElim, ⟨?_⟩, finZeroElim, hL⟩⟩
  · rintro ⟨_ | r, A, _, _, _, p, _, N, ⟨hp⟩, hA, hL⟩
    · exact ⟨⟨hp.lift (Fan.mk (𝟙_ _) finZeroElim), hp.hom_ext fun ⟨j⟩ => j.elim0,
        toUnit_unique _ _⟩, hL⟩
    · let S (j) := (Spec (CommRingCat.of (A j))).asOver (Spec (CommRingCat.of k))
      let q : ∀ j, S 0 ⟶ S j := Function.update (fun _ => 1) 0 (𝟙 (S 0))
      have hq : q 0 = 𝟙 _ := Function.update_self _ _ _
      have := isCocomm_of_retract (p 0) (hp.lift (Fan.mk _ q)) ((hp.fac _ ⟨0⟩).trans hq)
      exact (not_isSimple_pointDerivation (hA 0).2.1).elim
  · exact Fan.IsLimit.mk _ (fun s => toUnit _ ≫ inv (toUnit G)) (fun _ j => j.elim0)
      fun s m _ => (cancel_mono (toUnit G)).1 (toUnit_unique _ _)

end StatementNotions.AmpleGeneratorProductSanity

end
