/-
Tests for the category `C_q(G)` of a quantum group at a parameter that is not a root of unity
and for its fibre functor.
-/
import Canon.QuantumGroup.GenericCategory
import Canon.Lemmas.QuantumGroup.HighestWeight.ReducedVerma
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.QuantumGroup.Verma.Sanity
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.Tilting.RankOneTrace

/-!
# Tests for the category `C_q(G)` and its fibre functor

* Objects: the representations in `C_q(G)` are exactly the finite-dimensional representations
  of type 1; every simple module `V_λ` of dominant highest weight is the space of an object; the
  class is closed under isomorphisms, subrepresentations and duals; a representation on which a
  `K_i` acts as `-1` is not in it.
* Morphisms: they are the linear maps that commute with the action.  The objects `V_λ` have only
  scalar endomorphisms, there are no non-zero morphisms between `V_λ` and `V_μ` for `λ ≠ μ`, and
  every object is a direct sum of objects `V_λ`, so that the category is semisimple.
* Tensor product: the space of `X ⊗ Y` is the tensor product of the spaces, on which `K_μ` acts
  as `K_μ ⊗ K_μ` and `E_i` as `E_i ⊗ K_i + 1 ⊗ E_i`; the unit object is the trivial
  representation; every object has a dual; a tensor product `V_λ ⊗ V_μ` is a direct sum of
  modules `V_ν` with the multiplicities of the product of the Weyl characters.
* The fibre functor: its values on objects and morphisms, its structure maps, faithfulness,
  linearity; it reflects isomorphisms; it is exact: every morphism has a kernel and a cokernel
  in `C_q(G)`, which it sends to the kernel and the cokernel of the linear map, so that the
  monomorphisms and epimorphisms of `C_q(G)` are the morphisms that it sends to injective and
  to surjective maps; it is not full.
* The source's description of `V_λ`: the quotient of the Verma module by the submodule generated
  by the vectors `F_i ^ (⟨λ, α_i^∨⟩ + 1) v_λ`, with the character of Weyl's formula.
* Quantum `𝔰𝔩₂` at `q = 2`: the objects `V_n` of dimension `n + 1` and the rule of Clebsch and
  Gordan.
-/

namespace QuantumGroup

namespace GenericCategorySanity

open CategoryTheory MonoidalCategory

universe v

section Objects

variable {I : Type v} [Fintype I] (C : CartanDatum I) (q : ℂˣ) [hC : Fact C.IsFiniteType]
  [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Property. The representations in `C_q(G)` are exactly the finite-dimensional
representations of type 1: those spanned by vectors on which every `K_i` acts as a power of
`q_i`. -/
theorem isSumOfSimples_iff_isTypeOne
    (M : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C))) :
    genericCategory.isSumOfSimples C q M ↔
      IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ) :=
  exists_isRepHom_pi_simpleModule_iff two_ne_zero hC.out hq.out M.ρ

/-- Property. Every object of `C_q(G)` is a representation of type 1. -/
theorem isTypeOne_obj (X : genericCategory.category C q) :
    IsTypeOne q (RootDatum.rootLattice C) (RepModule X.obj.ρ) :=
  (isSumOfSimples_iff_isTypeOne C q X.obj).1 X.property

omit hC hq in
/-- Example. A representation isomorphic to a simple module `V_λ` of dominant highest weight
belongs to `C_q(G)`. -/
theorem isSumOfSimples_of_equiv_simpleModule {x : I → ℤ} (hx : C.IsDominant x)
    (M : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C)))
    (e : M.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (he : Hopf.IsRepHom M.ρ
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
      e.toLinearMap) :
    genericCategory.isSumOfSimples C q M := by
  refine ⟨1, fun _ => x, fun _ => hx,
    e.trans (LinearEquiv.funUnique (Fin 1) ℂ
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x))).symm, fun u => ?_⟩
  refine LinearMap.ext fun v => funext fun j => ?_
  exact LinearMap.congr_fun (he u) v

/-- Example. For every dominant weight `λ` the simple module `V_λ` is the space of an object of
`C_q(G)`: some object has a linear isomorphism onto `V_λ` that commutes with the action. -/
theorem exists_obj_equiv_simpleModule {x : I → ℤ} (hx : C.IsDominant x) :
    ∃ (X : genericCategory.category C q)
      (e : X.obj.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight x)),
      Hopf.IsRepHom X.obj.ρ
        (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
        e.toLinearMap := by
  classical
  have := finiteDimensional_simpleModule hC.out hq.out hx
  obtain ⟨M, e, he⟩ := Hopf.FDRep.exists_linearEquiv_isRepHom (k := ℂ)
    (A := Uq ℂ q (RootDatum.rootLattice C))
    (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
  exact ⟨⟨M, isSumOfSimples_of_equiv_simpleModule C q hx M e he⟩, e, he⟩

omit hC hq in
/-- Property. The class of representations in `C_q(G)` is closed under isomorphisms of
representations. -/
theorem isSumOfSimples_of_iso {M N : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C))}
    (φ : M ≅ N) (h : genericCategory.isSumOfSimples C q M) :
    genericCategory.isSumOfSimples C q N := by
  obtain ⟨n, x, hx, f, hf⟩ := h
  let g : N.V ≃ₗ[ℂ] M.V := LinearEquiv.ofLinearMap φ.inv.1 φ.hom.1
    (congrArg Subtype.val φ.hom_inv_id) (congrArg Subtype.val φ.inv_hom_id)
  exact ⟨n, x, hx, g.trans f, Hopf.IsRepHom.comp hf φ.inv.2⟩

/-- Property. The class of representations in `C_q(G)` is closed under subrepresentations: a
subspace of an object that is stable under the action is again a direct sum of simple modules
of dominant highest weights. -/
theorem isSumOfSimples_sub {M : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C))}
    (h : genericCategory.isSumOfSimples C q M) (W : Submodule ℂ M.V) (hW : M.IsStable W) :
    genericCategory.isSumOfSimples C q (M.sub W hW) := by
  rw [isSumOfSimples_iff_isTypeOne] at h ⊢
  let N : Submodule (Uq ℂ q (RootDatum.rootLattice C)) (RepModule M.ρ) :=
    { carrier := {v | (RepModule.of M.ρ).symm v ∈ W}
      add_mem' := fun ha hb => W.add_mem ha hb
      zero_mem' := W.zero_mem
      smul_mem' := fun u _ hv => hW u _ hv }
  let φ : N →ₗ[Uq ℂ q (RootDatum.rootLattice C)] RepModule (M.sub W hW).ρ :=
    { toFun := fun v => RepModule.of (M.sub W hW).ρ ⟨(RepModule.of M.ρ).symm v.1, v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact IsTypeOne.of_surjective_linearMap (IsTypeOne.submodule hq.out h N) φ
    fun w => ⟨⟨RepModule.of M.ρ ((RepModule.of (M.sub W hW).ρ).symm w).1,
      ((RepModule.of (M.sub W hW).ρ).symm w).2⟩, rfl⟩

/-- Property. The class of representations in `C_q(G)` is closed under duals: the dual space of
an object, on which the quantum group acts through the antipode, is again a direct sum of simple
modules of dominant highest weights. -/
theorem isSumOfSimples_rightDual {M : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C))}
    (h : genericCategory.isSumOfSimples C q M) : genericCategory.isSumOfSimples C q Mᘁ := by
  rw [isSumOfSimples_iff_isTypeOne] at h ⊢
  exact isTypeOne_repModule_dualRep hq.out M.ρ h

/-- Non-example. A representation on `ℂ` in which `K_i` acts as `-1` and the `E_j` and `F_j`
act as zero is finite-dimensional, but it is not in `C_q(G)`: it is not of type 1. -/
theorem not_isSumOfSimples_sign (i : I) :
    ¬ genericCategory.isSumOfSimples C q
      ⟨ℂ, Uq.scalarRep ℂ (Uq.signHom q (RootDatum.rootLattice C) (Finsupp.applyAddHom i))⟩ := by
  classical
  rw [isSumOfSimples_iff_isTypeOne]
  refine not_isTypeOne_of_K_eq_neg_one two_ne_zero hq.out _ (μ₀ := Finsupp.single i 1) ?_
  refine LinearMap.ext fun v => ?_
  rw [Uq.scalarRep_apply, Uq.signHom_K]
  simp

/-- Non-example. Not every finite-dimensional representation of the quantum group belongs to
`C_q(G)`, as soon as the Cartan datum has an index. -/
theorem isSumOfSimples_ne_top [Nonempty I] :
    genericCategory.isSumOfSimples C q ≠ ⊤ := fun h =>
  not_isSumOfSimples_sign C q (Classical.arbitrary I) (h ▸ trivial)

end Objects

section Morphisms

variable {I : Type v} [Fintype I] (C : CartanDatum I) (q : ℂˣ) [hC : Fact C.IsFiniteType]
  [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Property. A morphism of `C_q(G)` is a homomorphism of modules over the quantum group: its
linear map commutes with the action of every element. -/
theorem hom_apply_smul {X Y : genericCategory.category C q} (f : X ⟶ Y)
    (u : Uq ℂ q (RootDatum.rootLattice C)) (v : X.obj.V) :
    f.hom.1 (X.obj.ρ u v) = Y.obj.ρ u (f.hom.1 v) :=
  LinearMap.congr_fun (f.hom.2 u) v

/-- Property. Every linear map between the spaces of two objects of `C_q(G)` that commutes with
the action is the linear map of a morphism: the subcategory is full. -/
theorem exists_hom_eq {X Y : genericCategory.category C q} (g : X.obj.V →ₗ[ℂ] Y.obj.V)
    (hg : ∀ (u : Uq ℂ q (RootDatum.rootLattice C)) (v : X.obj.V),
      g (X.obj.ρ u v) = Y.obj.ρ u (g v)) :
    ∃ f : X ⟶ Y, f.hom.1 = g :=
  ⟨ObjectProperty.homMk ⟨g, fun u => LinearMap.ext (hg u)⟩, rfl⟩

/-- Property. Two morphisms of `C_q(G)` with the same linear map are equal. -/
theorem hom_ext_linearMap {X Y : genericCategory.category C q} {f g : X ⟶ Y}
    (h : f.hom.1 = g.hom.1) : f = g :=
  ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext h)

/-- Property (Schur's lemma). An object of `C_q(G)` whose representation is isomorphic to a
simple module `V_λ`, `λ` dominant, has only the scalar multiples of the identity as
endomorphisms. -/
theorem end_eq_smul_id {x : I → ℤ} (hx : C.IsDominant x) (X : genericCategory.category C q)
    (e : X.obj.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (he : Hopf.IsRepHom X.obj.ρ
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
      e.toLinearMap)
    (f : X ⟶ X) : ∃ c : ℂ, f = c • 𝟙 X := by
  classical
  have hs : IsSimpleModule (Uq ℂ q (RootDatum.rootLattice C))
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) :=
    isSimpleModule_simpleModule
      (Uq.serreDatum_wt_ne_one hq.out (LatticeDatum.separates_rootLattice C hC.out))
  have hfd := finiteDimensional_simpleModule hC.out hq.out hx
  let a := RepModule.equivOfIsRepHom e he
  let φ : Module.End (Uq ℂ q (RootDatum.rootLattice C))
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) :=
    a.toLinearMap ∘ₗ RepModule.mapOfIsRepHom f.hom.1 f.hom.2 ∘ₗ a.symm.toLinearMap
  obtain ⟨c, hc⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A :=
    Uq ℂ q (RootDatum.rootLattice C))
    (V := SimpleModule q (RootDatum.rootLattice C) (C.weight x)) ℂ).2 φ
  refine ⟨c, hom_ext_linearMap C q (LinearMap.ext fun v => ?_)⟩
  have h1 := LinearMap.congr_fun hc (e v)
  apply e.injective
  change e (f.hom.1 v) = e (c • v)
  rw [map_smul]
  change _ = e (f.hom.1 (e.symm (e v))) at h1
  rw [e.symm_apply_apply] at h1
  rw [← h1]
  rfl

/-- Property. There are no non-zero morphisms between objects of `C_q(G)` whose representations
are isomorphic to simple modules `V_λ` and `V_μ` of different dominant highest weights. -/
theorem hom_eq_zero_of_ne {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y)
    (hxy : x ≠ y) (X Y : genericCategory.category C q)
    (e : X.obj.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (he : Hopf.IsRepHom X.obj.ρ
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
      e.toLinearMap)
    (e' : Y.obj.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight y))
    (he' : Hopf.IsRepHom Y.obj.ρ
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight y)))
      e'.toLinearMap)
    (f : X ⟶ Y) : f = 0 := by
  classical
  have hsep := Uq.serreDatum_wt_ne_one hq.out (LatticeDatum.separates_rootLattice C hC.out)
  have hs : IsSimpleModule (Uq ℂ q (RootDatum.rootLattice C))
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) := isSimpleModule_simpleModule hsep
  have hs' : IsSimpleModule (Uq ℂ q (RootDatum.rootLattice C))
      (SimpleModule q (RootDatum.rootLattice C) (C.weight y)) := isSimpleModule_simpleModule hsep
  have hfd := finiteDimensional_simpleModule hC.out hq.out hx
  have ht := isTypeOne_simpleModule (C := C) (q := q) x
  let a := RepModule.equivOfIsRepHom e he
  let b := RepModule.equivOfIsRepHom e' he'
  let φ : SimpleModule q (RootDatum.rootLattice C) (C.weight x)
      →ₗ[Uq ℂ q (RootDatum.rootLattice C)]
      SimpleModule q (RootDatum.rootLattice C) (C.weight y) :=
    b.toLinearMap ∘ₗ RepModule.mapOfIsRepHom f.hom.1 f.hom.2 ∘ₗ a.symm.toLinearMap
  rcases φ.bijective_or_eq_zero with hφ | hφ
  · exfalso
    obtain ⟨z, -, hz⟩ := existsUnique_dominant_equiv_simpleModule
      (V := SimpleModule q (RootDatum.rootLattice C) (C.weight x)) hC.out hq.out ht
    exact hxy ((hz x ⟨hx, ⟨LinearEquiv.refl _ _⟩⟩).trans
      (hz y ⟨hy, ⟨LinearEquiv.ofBijective φ hφ⟩⟩).symm)
  · refine hom_ext_linearMap C q (LinearMap.ext fun v => ?_)
    have h1 := LinearMap.congr_fun hφ (e v)
    apply e'.injective
    change e' (f.hom.1 (e.symm (e v))) = 0 at h1
    rw [e.symm_apply_apply] at h1
    rw [h1]
    exact (map_zero e').symm

/-- Property. Objects of `C_q(G)` whose representations are isomorphic to simple modules of
different dominant highest weights are not isomorphic. -/
theorem isEmpty_iso_of_ne {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y)
    (hxy : x ≠ y) (X Y : genericCategory.category C q)
    (e : X.obj.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (he : Hopf.IsRepHom X.obj.ρ
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
      e.toLinearMap)
    (e' : Y.obj.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight y))
    (he' : Hopf.IsRepHom Y.obj.ρ
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight y)))
      e'.toLinearMap) :
    IsEmpty (X ≅ Y) := by
  refine ⟨fun φ => ?_⟩
  have hs : IsSimpleModule (Uq ℂ q (RootDatum.rootLattice C))
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) :=
    isSimpleModule_simpleModule
      (Uq.serreDatum_wt_ne_one hq.out (LatticeDatum.separates_rootLattice C hC.out))
  have : Nontrivial (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) :=
    IsSimpleModule.nontrivial (Uq ℂ q (RootDatum.rootLattice C)) _
  obtain ⟨w, hw⟩ := exists_ne (0 : SimpleModule q (RootDatum.rootLattice C) (C.weight x))
  have h0 : φ.hom = 0 := hom_eq_zero_of_ne C q hx hy hxy X Y e he e' he' φ.hom
  have h1 : (φ.hom ≫ φ.inv).hom.1 (e.symm w) = e.symm w := by
    rw [φ.hom_inv_id]
    rfl
  rw [h0, Limits.zero_comp] at h1
  have h2 : e.symm w = 0 := h1.symm
  exact hw ((map_eq_zero_iff e.symm e.symm.injective).1 h2)

/-- Property (semisimplicity). Every object `X` of `C_q(G)` is a direct sum, in the category,
of objects `S_j` whose representations are isomorphic to simple modules `V_λ` of dominant
highest weights: there are morphisms `ι_j : S_j ⟶ X` and `π_j : X ⟶ S_j` with
`ι_j ≫ π_j = 𝟙`, `ι_i ≫ π_j = 0` for `i ≠ j`, and `∑ j, π_j ≫ ι_j = 𝟙`. -/
theorem exists_decomposition (X : genericCategory.category C q) :
    ∃ (n : ℕ) (x : Fin n → I → ℤ) (S : Fin n → genericCategory.category C q) (ι : ∀ j, S j ⟶ X)
      (π : ∀ j, X ⟶ S j),
      (∀ j, C.IsDominant (x j)) ∧
      (∀ j, ∃ e : (S j).obj.V ≃ₗ[ℂ]
          SimpleModule q (RootDatum.rootLattice C) (C.weight (x j)),
        Hopf.IsRepHom (S j).obj.ρ
          (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))))
          e.toLinearMap) ∧
      (∀ j, ι j ≫ π j = 𝟙 (S j)) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
      ∑ j, π j ≫ ι j = 𝟙 X := by
  classical
  obtain ⟨n, x, hx, f, hf⟩ := X.property
  choose S e he using fun j => exists_obj_equiv_simpleModule C q (hx j)
  have hsingle : ∀ j, Hopf.IsRepHom (A := Uq ℂ q (RootDatum.rootLattice C))
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))))
      (Algebra.lsmul ℂ ℂ
        ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))))
      (LinearMap.single ℂ
        (fun j => SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))) j) :=
    fun j u => LinearMap.ext fun w =>
      Pi.single_smul (f := fun j => SimpleModule q (RootDatum.rootLattice C) (C.weight (x j)))
        j u w
  have hproj : ∀ j, Hopf.IsRepHom (A := Uq ℂ q (RootDatum.rootLattice C))
      (Algebra.lsmul ℂ ℂ
        ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))))
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))))
      (LinearMap.proj j) :=
    fun j u => rfl
  let ι : ∀ j, S j ⟶ X := fun j => ObjectProperty.homMk
    ⟨f.symm.toLinearMap ∘ₗ LinearMap.single ℂ _ j ∘ₗ (e j).toLinearMap,
      Hopf.IsRepHom.comp hf.symm (Hopf.IsRepHom.comp (hsingle j) (he j))⟩
  let π : ∀ j, X ⟶ S j := fun j => ObjectProperty.homMk
    ⟨(e j).symm.toLinearMap ∘ₗ LinearMap.proj j ∘ₗ f.toLinearMap,
      Hopf.IsRepHom.comp (he j).symm (Hopf.IsRepHom.comp (hproj j) hf)⟩
  refine ⟨n, x, S, ι, π, hx, fun j => ⟨e j, he j⟩, fun j => ?_, fun i j hij => ?_, ?_⟩
  · refine hom_ext_linearMap C q (LinearMap.ext fun v => ?_)
    change (e j).symm ((f (f.symm (Pi.single j (e j v)))) j) = v
    rw [f.apply_symm_apply, Pi.single_eq_same, (e j).symm_apply_apply]
  · refine hom_ext_linearMap C q (LinearMap.ext fun v => ?_)
    change (e j).symm ((f (f.symm (Pi.single i (e i v)))) j) = 0
    rw [f.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hij), map_zero]
  · refine hom_ext_linearMap C q (LinearMap.ext fun v => ?_)
    let toLin : (X ⟶ X) →+ (X.obj.V →ₗ[ℂ] X.obj.V) :=
      AddMonoidHom.mk' (fun g => g.hom.1) fun _ _ => rfl
    change toLin (∑ j, π j ≫ ι j) v = v
    rw [map_sum, LinearMap.sum_apply]
    have h1 : ∀ j, toLin (π j ≫ ι j) v = f.symm (Pi.single j (f v j)) := fun j => by
      change f.symm (Pi.single j (e j ((e j).symm (f v j)))) = _
      rw [(e j).apply_symm_apply]
    simp only [h1]
    rw [← map_sum, Finset.univ_sum_single, f.symm_apply_apply]

end Morphisms

section Tensor

variable {I : Type v} [Fintype I] (C : CartanDatum I) (q : ℂˣ) [hC : Fact C.IsFiniteType]
  [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Property. The tensor product of two objects of `C_q(G)` is their tensor product as
representations: its space is the tensor product of the two spaces. -/
theorem tensorObj_obj (X Y : genericCategory.category C q) : (X ⊗ Y).obj = X.obj ⊗ Y.obj :=
  rfl

/-- Property. On a tensor product of two objects the generator `K_μ` acts as `K_μ ⊗ K_μ`. -/
theorem tensorObj_K_tmul (X Y : genericCategory.category C q) (μ : I →₀ ℤ) (v : X.obj.V)
    (w : Y.obj.V) :
    (X ⊗ Y).obj.ρ (Uq.K ℂ q (RootDatum.rootLattice C) μ) (v ⊗ₜ[ℂ] w) =
      X.obj.ρ (Uq.K ℂ q (RootDatum.rootLattice C) μ) v ⊗ₜ[ℂ]
        Y.obj.ρ (Uq.K ℂ q (RootDatum.rootLattice C) μ) w := by
  change Hopf.tensorRep X.obj.ρ Y.obj.ρ _ _ = _
  rw [Hopf.tensorRep_of_isGroupLikeElem _ _ (Uq.isGroupLikeElem_K μ), TensorProduct.map_tmul]

/-- Property. On a tensor product of two objects the generator `E_i` acts through the coproduct
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorObj_E_tmul (X Y : genericCategory.category C q) (i : I) (v : X.obj.V) (w : Y.obj.V) :
    (X ⊗ Y).obj.ρ (Uq.E ℂ q (RootDatum.rootLattice C) i) (v ⊗ₜ[ℂ] w) =
      X.obj.ρ (Uq.E ℂ q (RootDatum.rootLattice C) i) v ⊗ₜ[ℂ]
          Y.obj.ρ (Uq.K ℂ q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) w +
        v ⊗ₜ[ℂ] Y.obj.ρ (Uq.E ℂ q (RootDatum.rootLattice C) i) w := by
  change Hopf.tensorRep X.obj.ρ Y.obj.ρ _ _ = _
  rw [Hopf.tensorRep_of_comul_eq X.obj.ρ Y.obj.ρ
    (g := Uq.K ℂ q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
    ((Uq.comul_apply _).trans (Uq.comul_E i))]
  rfl

/-- Property. The unit object of `C_q(G)` is the trivial representation, the space `ℂ` on which
the quantum group acts through its counit: every `K_μ` acts as the identity and every `E_i` and
`F_i` as zero. -/
theorem tensorUnit_obj (μ : I →₀ ℤ) (i : I) (c : ℂ) :
    (𝟙_ (genericCategory.category C q)).obj =
        Hopf.FDRep.trivial ℂ (Uq ℂ q (RootDatum.rootLattice C)) ∧
      (𝟙_ (genericCategory.category C q)).obj.ρ (Uq.K ℂ q (RootDatum.rootLattice C) μ) c = c ∧
      (𝟙_ (genericCategory.category C q)).obj.ρ (Uq.E ℂ q (RootDatum.rootLattice C) i) c = 0 ∧
      (𝟙_ (genericCategory.category C q)).obj.ρ (Uq.F ℂ q (RootDatum.rootLattice C) i) c = 0 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change Coalgebra.counit (R := ℂ) (Uq.K ℂ q (RootDatum.rootLattice C) μ) * c = c
    rw [Uq.counit_apply, Uq.counit_K, one_mul]
  · change Coalgebra.counit (R := ℂ) (Uq.E ℂ q (RootDatum.rootLattice C) i) * c = 0
    rw [Uq.counit_apply, Uq.counit_E, zero_mul]
  · change Coalgebra.counit (R := ℂ) (Uq.F ℂ q (RootDatum.rootLattice C) i) * c = 0
    rw [Uq.counit_apply, Uq.counit_F, zero_mul]

/-- Property (rigidity). Every object of `C_q(G)` has a dual in `C_q(G)`: the dual
representation, with the evaluation and the coevaluation of the representations. -/
theorem exists_exactPairing (X : genericCategory.category C q) :
    ∃ Y : genericCategory.category C q, Y.obj = (X.obj)ᘁ ∧ Nonempty (ExactPairing X Y) :=
  ⟨⟨(X.obj)ᘁ, isSumOfSimples_rightDual C q X.property⟩, rfl,
    ⟨{ coevaluation' := ObjectProperty.homMk (η_ X.obj (X.obj)ᘁ)
       evaluation' := ObjectProperty.homMk (ε_ X.obj (X.obj)ᘁ)
       coevaluation_evaluation' :=
         ObjectProperty.hom_ext _ (ExactPairing.coevaluation_evaluation X.obj (X.obj)ᘁ)
       evaluation_coevaluation' :=
         ObjectProperty.hom_ext _ (ExactPairing.evaluation_coevaluation X.obj (X.obj)ᘁ) }⟩⟩

/-- The representation of the object `X` of `C_q(G)` is a copy of the simple module `V_λ` of
the highest weight `λ` with coordinates `x`: some linear isomorphism from the space of `X` onto
`V_λ` commutes with the action of the quantum group. -/
def IsCopy (X : genericCategory.category C q) (x : I → ℤ) : Prop :=
  ∃ e : X.obj.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight x),
    Hopf.IsRepHom X.obj.ρ
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
      e.toLinearMap

/-- Property (fusion rules). The tensor product of two objects of `C_q(G)` whose representations
are the simple modules `V_λ` and `V_μ` is isomorphic to a direct sum of simple modules `V_ν`,
with the multiplicities of the classical representations: the product of the Weyl characters
`χ_λ χ_μ` is the sum of the Weyl characters of the summands. -/
theorem exists_tensorObj_equiv_pi_simpleModule {x y : I → ℤ} (hx : C.IsDominant x)
    (hy : C.IsDominant y) (X Y : genericCategory.category C q) (hX : IsCopy C q X x)
    (hY : IsCopy C q Y y) :
    ∃ (n : ℕ) (z : Fin n → I → ℤ), (∀ j, C.IsDominant (z j)) ∧
      (∃ g : (X ⊗ Y).obj.V ≃ₗ[ℂ]
          ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))),
        Hopf.IsRepHom (X ⊗ Y).obj.ρ
          (Algebra.lsmul ℂ ℂ
            ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))))
          g.toLinearMap) ∧
      C.weylCharacter x * C.weylCharacter y = ∑ j, C.weylCharacter (z j) := by
  obtain ⟨e, he⟩ := hX
  obtain ⟨e', he'⟩ := hY
  classical
  obtain ⟨n, z, hz, ⟨f, hf⟩, hχ⟩ :=
    exists_tensorRep_simpleModule_equiv (k := ℂ) (q := q) two_ne_zero hC.out hq.out hx hy
  exact ⟨n, z, hz, ⟨(TensorProduct.congr e e').trans f,
    Hopf.IsRepHom.comp hf (Hopf.IsRepHom.tensor he he')⟩, hχ⟩

end Tensor

section FiberFunctor

variable {I : Type v} [Fintype I] (C : CartanDatum I) (q : ℂˣ) [hC : Fact C.IsFiniteType]
  [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Value. The three components of `C_q(G)` with its fibre functor are the category of the
direct sums of modules `V_λ`, the forgetful functor, and its monoidal structure. -/
theorem genericCategory_components :
    (genericCategory C q).1 = genericCategory.category C q ∧
      (genericCategory C q).2.1 = genericCategory.forget C q ∧
      (genericCategory C q).2.2 = genericCategory.forgetMonoidal C q :=
  ⟨rfl, rfl, rfl⟩

/-- Value. The fibre functor of `C_q(G)` sends an object to the vector space of its
representation and a morphism to its linear map. -/
theorem genericCategory_fiber_map_apply {X Y : (genericCategory C q).1} (f : X ⟶ Y)
    (v : X.obj.V) :
    ((((genericCategory C q).2.1.obj X : FGModuleCat ℂ) : Type) = X.obj.V) ∧
      ((genericCategory C q).2.1.map f).hom.hom v = f.hom.1 v :=
  ⟨rfl, rfl⟩

/-- Value. The fibre functor sends an object of `C_q(G)` to the vector space of its
representation. -/
theorem forget_obj (X : genericCategory.category C q) :
    (((genericCategory.forget C q).obj X : FGModuleCat ℂ) : Type) = X.obj.V :=
  rfl

/-- Value. The fibre functor sends a morphism of `C_q(G)` to its linear map. -/
theorem forget_map_apply {X Y : genericCategory.category C q} (f : X ⟶ Y) (v : X.obj.V) :
    ((genericCategory.forget C q).map f).hom.hom v = f.hom.1 v :=
  rfl

/-- Value. The fibre functor sends a tensor product of objects to the tensor product of the
vector spaces, and the unit object to `ℂ`. -/
theorem forget_obj_tensorObj (X Y : genericCategory.category C q) :
    (genericCategory.forget C q).obj (X ⊗ Y) =
        (genericCategory.forget C q).obj X ⊗ (genericCategory.forget C q).obj Y ∧
      (genericCategory.forget C q).obj (𝟙_ (genericCategory.category C q)) = 𝟙_ (FGModuleCat ℂ) :=
  ⟨rfl, rfl⟩

/-- Value. The structure map `F X ⊗ F Y ⟶ F (X ⊗ Y)` of the fibre functor sends `v ⊗ w` to
`v ⊗ w`. -/
theorem fiberFunctor_μ_tmul (X Y : genericCategory.category C q) (v : X.obj.V) (w : Y.obj.V) :
    (Functor.LaxMonoidal.μ (genericCategory.forget C q) X Y).hom.hom (v ⊗ₜ[ℂ] w) =
      v ⊗ₜ[ℂ] w :=
  rfl

/-- Value. The structure map `ℂ ⟶ F 𝟙` of the fibre functor is the identity of `ℂ`. -/
theorem fiberFunctor_ε_apply (c : ℂ) :
    (Functor.LaxMonoidal.ε (genericCategory.forget C q)).hom.hom c = c :=
  rfl

/-- Property. The fibre functor is faithful: a morphism of `C_q(G)` is determined by its linear
map. -/
theorem forget_faithful : (genericCategory.forget C q).Faithful where
  map_injective {_ _} _ _ h :=
    hom_ext_linearMap C q (congrArg (fun g => g.hom.hom) h)

/-- Property. The fibre functor is additive. -/
theorem forget_additive : (genericCategory.forget C q).Additive where
  map_add := rfl

/-- Property. The fibre functor is linear over `ℂ`. -/
theorem forget_map_smul {X Y : genericCategory.category C q} (c : ℂ) (f : X ⟶ Y) :
    (genericCategory.forget C q).map (c • f) = c • (genericCategory.forget C q).map f :=
  rfl

/-- Property. The dimension of the space of a tensor product of two objects is the product of
the dimensions of the two spaces. -/
theorem finrank_forget_obj_tensorObj (X Y : genericCategory.category C q) :
    Module.finrank ℂ ((genericCategory.forget C q).obj (X ⊗ Y)) =
      Module.finrank ℂ ((genericCategory.forget C q).obj X) *
        Module.finrank ℂ ((genericCategory.forget C q).obj Y) :=
  Module.finrank_tensorProduct (R := ℂ) (S := ℂ) (M := X.obj.V) (M' := Y.obj.V)

/-- Property. The fibre functor reflects isomorphisms: a morphism of `C_q(G)` whose linear map
is bijective is an isomorphism. -/
theorem isIso_of_bijective {X Y : genericCategory.category C q} (f : X ⟶ Y)
    (h : Function.Bijective ((genericCategory.forget C q).map f).hom.hom) : IsIso f := by
  have h1 : IsIso f.hom :=
    (Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f.hom.1 h) f.hom.2).isIso_hom
  exact ⟨ObjectProperty.homMk (inv f.hom),
    ObjectProperty.hom_ext _ (IsIso.hom_inv_id f.hom),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id f.hom)⟩

/-- Property (exactness on the left). Every morphism `f : X ⟶ Y` of `C_q(G)` has a kernel in
`C_q(G)` that the fibre functor sends to the kernel of the linear map of `f`: there are an
object `K` and a morphism `ι : K ⟶ X` with `ι ≫ f = 0` whose linear map is injective with range
the kernel of the linear map of `f`. -/
theorem exists_kernel {X Y : genericCategory.category C q} (f : X ⟶ Y) :
    ∃ (K : genericCategory.category C q) (ι : K ⟶ X), ι ≫ f = 0 ∧
      Function.Injective ((genericCategory.forget C q).map ι).hom.hom ∧
      LinearMap.range ((genericCategory.forget C q).map ι).hom.hom =
        LinearMap.ker ((genericCategory.forget C q).map f).hom.hom :=
  ⟨⟨X.obj.sub (LinearMap.ker f.hom.1) (Hopf.FDRep.isStable_ker f.hom),
      isSumOfSimples_sub C q X.property _ _⟩,
    ObjectProperty.homMk (Hopf.FDRep.subInclusion X.obj _ _),
    hom_ext_linearMap C q (LinearMap.ext fun w => w.2), Subtype.val_injective,
    Submodule.range_subtype _⟩

/-- Property (exactness on the right). Every morphism `f : X ⟶ Y` of `C_q(G)` has a cokernel in
`C_q(G)` that the fibre functor sends to the cokernel of the linear map of `f`: there are an
object `K` and a morphism `π : Y ⟶ K` with `f ≫ π = 0` whose linear map is surjective with
kernel the range of the linear map of `f`. -/
theorem exists_cokernel {X Y : genericCategory.category C q} (f : X ⟶ Y) :
    ∃ (K : genericCategory.category C q) (π : Y ⟶ K), f ≫ π = 0 ∧
      Function.Surjective ((genericCategory.forget C q).map π).hom.hom ∧
      LinearMap.ker ((genericCategory.forget C q).map π).hom.hom =
        LinearMap.range ((genericCategory.forget C q).map f).hom.hom := by
  classical
  have hfin : FiniteDimensional ℂ (RepModule Y.obj.ρ) :=
    inferInstanceAs (FiniteDimensional ℂ Y.obj.V)
  have hss : IsSemisimpleModule (Uq ℂ q (RootDatum.rootLattice C)) (RepModule Y.obj.ρ) :=
    Uq.isSemisimpleModule_of_finiteDimensional two_ne_zero hC.out hq.out
      (addSubgroup_closure_range_single_one I)
  let N : Submodule (Uq ℂ q (RootDatum.rootLattice C)) (RepModule Y.obj.ρ) :=
    LinearMap.range (RepModule.mapOfIsRepHom f.hom.1 f.hom.2)
  obtain ⟨N', hN'⟩ := exists_isCompl N
  let pr := Submodule.projectionOnto N' N hN'.symm
  let W : Submodule ℂ Y.obj.V :=
    (N'.restrictScalars ℂ).comap (RepModule.of Y.obj.ρ).toLinearMap
  have hW : Y.obj.IsStable W := fun u w hw => N'.smul_mem u hw
  let K : genericCategory.category C q :=
    ⟨Y.obj.sub W hW, isSumOfSimples_sub C q Y.property W hW⟩
  let π : Y ⟶ K := ObjectProperty.homMk
    ⟨{ toFun := fun y => ⟨(RepModule.of Y.obj.ρ).symm (pr (RepModule.of Y.obj.ρ y)).1,
          (pr (RepModule.of Y.obj.ρ y)).2⟩
       map_add' := fun a b => by
         refine Subtype.ext ?_
         change ((pr (RepModule.of Y.obj.ρ (a + b))).1 : RepModule Y.obj.ρ) = _
         rw [map_add, map_add]
         rfl
       map_smul' := fun c a => by
         refine Subtype.ext ?_
         change ((pr (RepModule.of Y.obj.ρ (c • a))).1 : RepModule Y.obj.ρ) = _
         rw [map_smul, LinearMap.map_smul_of_tower]
         rfl },
      fun u => LinearMap.ext fun y => Subtype.ext (by
        change ((pr (u • RepModule.of Y.obj.ρ y)).1 : RepModule Y.obj.ρ) = _
        rw [map_smul]
        rfl)⟩
  have hπ : ∀ y : Y.obj.V, π.hom.1 y = 0 ↔ RepModule.of Y.obj.ρ y ∈ N := fun y => by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hN'.symm]
    constructor
    · intro h
      exact Subtype.ext (congrArg Subtype.val h)
    · intro h
      exact Subtype.ext (congrArg Subtype.val h)
  refine ⟨K, π, hom_ext_linearMap C q (LinearMap.ext fun x => (hπ _).2 ⟨_, rfl⟩), ?_, ?_⟩
  · intro w
    refine ⟨w.1, Subtype.ext ?_⟩
    change ((pr (RepModule.of Y.obj.ρ w.1)).1 : RepModule Y.obj.ρ) = _
    rw [show pr (RepModule.of Y.obj.ρ w.1) = ⟨RepModule.of Y.obj.ρ w.1, w.2⟩ from
      Submodule.projectionOnto_apply_left hN'.symm ⟨RepModule.of Y.obj.ρ w.1, w.2⟩]
    rfl
  · ext y
    exact (hπ y).trans ⟨fun ⟨x, hx⟩ => ⟨(RepModule.of X.obj.ρ).symm x, hx⟩,
      fun ⟨x, hx⟩ => ⟨RepModule.of X.obj.ρ x, hx⟩⟩

/-- Property. A morphism of `C_q(G)` is a monomorphism if and only if the fibre functor sends
it to an injective linear map. -/
theorem mono_iff_injective {X Y : genericCategory.category C q} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective ((genericCategory.forget C q).map f).hom.hom := by
  constructor
  · intro hf
    obtain ⟨K, ι, h, -, hι⟩ := exists_kernel C q f
    have h0 : ι = 0 := (cancel_mono f).1 (h.trans Limits.zero_comp.symm)
    rw [← LinearMap.ker_eq_bot, ← hι, h0]
    exact LinearMap.range_zero
  · intro hf
    exact ⟨fun g g' hgg' => hom_ext_linearMap C q (LinearMap.ext fun x =>
      hf (LinearMap.congr_fun (congrArg (fun t : _ ⟶ Y => t.hom.1) hgg') x))⟩

/-- Property. A morphism of `C_q(G)` is an epimorphism if and only if the fibre functor sends
it to a surjective linear map. -/
theorem epi_iff_surjective {X Y : genericCategory.category C q} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective ((genericCategory.forget C q).map f).hom.hom := by
  constructor
  · intro hf
    obtain ⟨K, π, h, -, hπ⟩ := exists_cokernel C q f
    have h0 : π = 0 := (cancel_epi f).1 (h.trans Limits.comp_zero.symm)
    rw [← LinearMap.range_eq_top, ← hπ, h0]
    exact LinearMap.ker_zero
  · intro hf
    exact ⟨fun g g' hgg' => hom_ext_linearMap C q (LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := hf y
      exact LinearMap.congr_fun (congrArg (fun t : X ⟶ _ => t.hom.1) hgg') x)⟩

end FiberFunctor

section Source

variable {I : Type v} [Fintype I] (C : CartanDatum I) (q : ℂˣ) [hC : Fact C.IsFiniteType]
  [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Property. For a dominant weight `λ`, an object of `C_q(G)` whose representation is the
simple module `V_λ` is the quotient of the Verma module `M_λ` by the submodule `J_λ` generated
by the vectors `F_i ^ (⟨λ, α_i^∨⟩ + 1) v_λ`: its space has a linear isomorphism onto that
quotient which commutes with the action. -/
theorem exists_equiv_verma_quotient {x : I → ℤ} (hx : C.IsDominant x)
    (X : genericCategory.category C q)
    (e : X.obj.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (he : Hopf.IsRepHom X.obj.ρ
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
      e.toLinearMap) :
    ∃ e' : X.obj.V ≃ₗ[ℂ]
        (VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⧸
          Submodule.span (Uq ℂ q (RootDatum.rootLattice C)) (Set.range fun i : I =>
            Uq.F ℂ q (RootDatum.rootLattice C) i ^ ((x i).toNat + 1) •
              vermaVac q (RootDatum.rootLattice C) (C.weight x))),
      Hopf.IsRepHom X.obj.ρ
        (Algebra.lsmul ℂ ℂ
          (VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⧸
            Submodule.span (Uq ℂ q (RootDatum.rootLattice C)) (Set.range fun i : I =>
              Uq.F ℂ q (RootDatum.rootLattice C) i ^ ((x i).toNat + 1) •
                vermaVac q (RootDatum.rootLattice C) (C.weight x))))
        e'.toLinearMap := by
  classical
  have hJ := sSup_eq_span_F_pow_smul_vermaVac hC.out hq.out hx fun J _ =>
    Uq.isSemisimpleModule_of_finiteDimensional two_ne_zero hC.out hq.out
      (addSubgroup_closure_range_single_one I)
  have hsep := Uq.serreDatum_wt_ne_one hq.out (LatticeDatum.separates_rootLattice C hC.out)
  let g : SimpleModule q (RootDatum.rootLattice C) (C.weight x)
      ≃ₗ[Uq ℂ q (RootDatum.rootLattice C)] _ :=
    Submodule.quotEquivOfEq _ _ ((VermaModuleB.maximalSubmodule_eq_sSup hsep).trans hJ)
  exact ⟨e.trans (g.restrictScalars ℂ),
    Hopf.IsRepHom.comp (fun u => LinearMap.ext fun w => map_smul g u w) he⟩

/-- Property. The character of an object of `C_q(G)` whose representation is the simple module
`V_λ` is given by Weyl's character formula. -/
theorem character_eq_weylCharacter {x : I → ℤ} (hx : C.IsDominant x)
    (X : genericCategory.category C q)
    (e : X.obj.V ≃ₗ[ℂ] SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (he : Hopf.IsRepHom X.obj.ρ
      (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
      e.toLinearMap) :
    character q (RootDatum.rootLattice C) (RepModule X.obj.ρ) =
      AddMonoidAlgebra.mapDomain C.weight (C.weylCharacter x) := by
  classical
  rw [character_congr (RepModule.equivOfIsRepHom e he)]
  exact character_simpleModule hC.out hq.out hx

end Source

section SlTwo

/-- The Cartan datum of type `A₁` is of finite type. -/
theorem fact_isFiniteType_typeA_one : Fact (CartanDatum.typeA 1).IsFiniteType :=
  ⟨CartanDatum.isFiniteType_typeA_one⟩

/-- The complex number `2` is not a root of unity. -/
theorem fact_two_pow_ne_one :
    Fact (∀ n : ℕ, n ≠ 0 → Units.mk0 (2 : ℂ) two_ne_zero ^ n ≠ 1) :=
  ⟨units_two_pow_ne_one⟩

attribute [local instance] fact_isFiniteType_typeA_one fact_two_pow_ne_one

/-- Example (quantum `𝔰𝔩₂` at `q = 2`). For every `n` the category `C_q(SL₂)` has an object
whose representation is the simple module `V_n` of highest weight `n`, and the fibre functor
sends it to a space of dimension `n + 1`. -/
theorem exists_obj_finrank_eq (n : ℕ) :
    ∃ (X : genericCategory.category (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero))
      (e : X.obj.V ≃ₗ[ℂ] SimpleModule (Units.mk0 (2 : ℂ) two_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1))
        ((CartanDatum.typeA 1).weight fun _ => (n : ℤ))),
      Hopf.IsRepHom X.obj.ρ
        (Algebra.lsmul ℂ ℂ (SimpleModule (Units.mk0 (2 : ℂ) two_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1))
          ((CartanDatum.typeA 1).weight fun _ => (n : ℤ))))
        e.toLinearMap ∧
      Module.finrank ℂ ((genericCategory.forget (CartanDatum.typeA 1)
        (Units.mk0 (2 : ℂ) two_ne_zero)).obj X) = n + 1 := by
  obtain ⟨X, e, he⟩ := exists_obj_equiv_simpleModule (CartanDatum.typeA 1)
    (Units.mk0 (2 : ℂ) two_ne_zero) (x := fun _ => (n : ℤ)) fun _ => Int.natCast_nonneg n
  refine ⟨X, e, he, e.finrank_eq.trans ?_⟩
  refine VermaSanity.finrank_simpleModule _ _ _ units_two_pow_ne_one n ?_
  change (CartanDatum.typeA 1).weight (fun _ => (n : ℤ)) (Finsupp.single default 1) = _
  rw [CartanDatum.weight_single, one_mul]

/-- Non-example (quantum `𝔰𝔩₂` at `q = 2`). The fibre functor is not full: the object `V_1` has
only scalar endomorphisms, while its space has dimension two. -/
theorem forget_not_full :
    ¬ (genericCategory.forget (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero)).Full := by
  intro hfull
  obtain ⟨X, e, he, hdim⟩ := exists_obj_finrank_eq 1
  have h2 : Module.finrank ℂ X.obj.V = 2 := hdim
  let b : Module.Basis (Fin 2) ℂ X.obj.V := Module.finBasisOfFinrankEq ℂ X.obj.V h2
  let g : X.obj.V →ₗ[ℂ] X.obj.V := b.constr ℂ ![b 0, 0]
  obtain ⟨f, hf⟩ := (genericCategory.forget (CartanDatum.typeA 1)
    (Units.mk0 (2 : ℂ) two_ne_zero)).map_surjective
    (X := X) (Y := X) (FGModuleCat.ofHom g)
  obtain ⟨c, hc⟩ := end_eq_smul_id (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero)
    (x := fun _ => ((1 : ℕ) : ℤ)) (fun _ => Int.natCast_nonneg 1) X e he f
  have hg : f.hom.1 = g := congrArg (fun t => t.hom.hom) hf
  have h3 : ∀ v, g v = c • v := fun v => by
    rw [← hg, hc]
    rfl
  have h0 : g (b 0) = b 0 := by simp [g]
  have h1 : g (b 1) = 0 := by simp [g]
  rw [h3] at h0 h1
  have hc0 : c = 0 := (smul_eq_zero.mp h1).resolve_right (b.ne_zero 1)
  rw [hc0, zero_smul] at h0
  exact b.ne_zero 0 h0.symm

/-- Example (the rule of Clebsch and Gordan for quantum `𝔰𝔩₂` at `q = 2`). In `C_q(SL₂)` the
tensor product of objects whose representations are `V_a` and `V_b` is isomorphic, as a
representation, to the direct sum of the modules `V_(a + b - 2 l)`, `0 ≤ l ≤ min a b`. -/
theorem exists_tensorObj_equiv_clebschGordan (a b : ℕ)
    (X Y : genericCategory.category (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero))
    (hX : IsCopy (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) X fun _ => (a : ℤ))
    (hY : IsCopy (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) Y fun _ => (b : ℤ)) :
    ∃ g : (X ⊗ Y).obj.V ≃ₗ[ℂ]
        ((l : Fin (min a b + 1)) → SimpleModule (Units.mk0 (2 : ℂ) two_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1))
          ((CartanDatum.typeA 1).weight fun _ => (a : ℤ) + b - 2 * ((l : ℕ) : ℤ))),
      Hopf.IsRepHom (X ⊗ Y).obj.ρ
        (Algebra.lsmul ℂ ℂ
          ((l : Fin (min a b + 1)) → SimpleModule (Units.mk0 (2 : ℂ) two_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 1))
            ((CartanDatum.typeA 1).weight fun _ => (a : ℤ) + b - 2 * ((l : ℕ) : ℤ))))
        g.toLinearMap := by
  obtain ⟨e, he⟩ := hX
  obtain ⟨e', he'⟩ := hY
  obtain ⟨f, hf⟩ := VermaSanity.exists_tensorRep_simpleModule_equiv_of_unique
    (CartanDatum.typeA 1) (k := ℂ) (q := Units.mk0 (2 : ℂ) two_ne_zero) two_ne_zero
    units_two_pow_ne_one a b
  exact ⟨(TensorProduct.congr e e').trans f,
    Hopf.IsRepHom.comp hf (Hopf.IsRepHom.tensor he he')⟩

end SlTwo

end GenericCategorySanity

end QuantumGroup
