import Canon.Subfactor.EvenPartAlgebra
import Canon.Subfactor.EvenPart.Sanity
import Canon.Lemmas.Subfactor.TwistedCentral
import Canon.Lemmas.VonNeumann.SimpleFactor
import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Subfactor.Witnesses.EvenPermutations
import Canon.Subfactor.Index.Sanity
import Canon.VonNeumann.Hyperfinite

/-!
# Tests for the algebra object of a subfactor

The algebra object of a subfactor `N ≤ M` of finite index is the algebra object
`Subfactor.EvenBimod.algebra` of `N` seen as a subalgebra of the algebra `M`. The first tests
are about that algebra object for any subalgebra `N` of an algebra `M`; the last section is about
subfactors.

The algebra object of a subalgebra `N` of `M` is the bimodule `M` with the multiplication and the
unit of `M`: its elements are the elements of `M`, its unit morphism sends an element of `N` to
itself and its multiplication morphism sends the class of `x ⊗ y` to the product `x * y`. Its
unit morphism is a monomorphism and its multiplication morphism is an epimorphism, its
endomorphisms are the ring endomorphisms of `M` that fix `N`, and it is isomorphic to the trivial
algebra object, the unit object `N`, exactly when `N` is all of `M`; if `M` is simple, it maps
to the trivial algebra object only in that case. For a crossed product by the
group with two elements its underlying object is the direct sum of the unit object and of an
object whose tensor square is the unit object.

For a subfactor `N ≤ M` of finite index the algebra object is the algebra `M` in the same sense,
and it is the trivial algebra object exactly when `N = M`. For the fixed points of an
automorphism of order two of the von Neumann algebra of a group, a subfactor of index two, it is
the direct sum of the unit object and of an object of order two; a hyperfinite subfactor of index
two is an instance, and there the unit morphism and the multiplication morphism of the algebra
object are the inclusion of `N` and the multiplication of `M` on the elements of `M`.
-/

namespace Subfactor

namespace EvenPartAlgebraSanity

universe w u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite MonObj
  ModuleCat.Algebra

section

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- The underlying object of the algebra object is the bimodule `M`. -/
theorem algebra_X_obj : (EvenBimod.algebra N).X.obj = inclusionBimodule N := rfl

/-- The algebra object is the algebra `M`: its underlying bimodule is `M` with the action
`a m b`, its multiplication sends the class of `m ⊗ m'` to `m * m'`, and its unit sends an
element of `N` to itself. -/
theorem exists_addEquiv_algebra :
    ∃ e : M ≃+ (EvenBimod.algebra N).X.obj.toModuleCat,
      (∀ (a b : N) (m : M), (a ⊗ₜ[k] op b) • e m = e (a * m * b)) ∧
      (∀ m m' : M,
        (μ[(EvenBimod.algebra N).X]).hom.hom (bimodTensor.tmul (e m) (e m')) = e (m * m')) ∧
      ∀ a : N, (η[(EvenBimod.algebra N).X]).hom.hom (regularBimod.equiv k N a) = e a :=
  ⟨inclusionBimodule.equiv N, fun a b m => inclusionBimodule.smul_equiv N a (op b) m,
    fun m m' => inclusionBimodule.mul_tmul N m m', fun a => inclusionBimodule.unit_apply N a⟩

/-- The unit morphism is the inclusion of `N` in `M` itself: the elements of the algebra object
are the elements of `M`, and the unit morphism sends an element `a` of `N` to the element `a`. -/
theorem one_apply (a : N) (x : (EvenBimod.algebra N).X.obj.toModuleCat) :
    (η[(EvenBimod.algebra N).X]).hom.hom (regularBimod.equiv k N a) = x ↔
      (regularBimod.equiv k M).symm x = (a : M) :=
  ⟨fun h => h ▸ rfl, fun h => (regularBimod.equiv k M).symm.injective h.symm⟩

/-- The multiplication morphism is the multiplication of `M` itself: for two elements `x` and
`y` of the algebra object, which are elements of `M`, it sends the class of `x ⊗ y` to the
product `x * y`. -/
theorem mul_tmul (x y : (EvenBimod.algebra N).X.obj.toModuleCat) :
    (regularBimod.equiv k M).symm
        ((μ[(EvenBimod.algebra N).X]).hom.hom (bimodTensor.tmul x y)) =
      (regularBimod.equiv k M).symm x * (regularBimod.equiv k M).symm y :=
  congrArg (regularBimod.equiv k M).symm
    (inclusionBimodule.mul_tmul N ((regularBimod.equiv k M).symm x)
      ((regularBimod.equiv k M).symm y))

/-- The unit morphism of the algebra object is an isomorphism exactly when `N` is all of `M`. -/
theorem isIso_unit_iff : IsIso (inclusionBimodule.unit N) ↔ N = ⊤ := by
  have hb : IsIso (inclusionBimodule.unit N) ↔
      Function.Bijective (inclusionBimodule.unit N).hom :=
    (ConcreteCategory.isIso_iff_bijective (C := ModuleCat.{u} (N ⊗[k] Nᵐᵒᵖ))
      (inclusionBimodule.unit N))
  rw [hb]
  constructor
  · intro h
    refine Algebra.eq_top_iff.mpr fun m => ?_
    obtain ⟨a, ha⟩ := h.2 (inclusionBimodule.equiv N m)
    obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective a
    rw [inclusionBimodule.unit_apply] at ha
    have := (inclusionBimodule.equiv N).injective ha
    exact this ▸ a.2
  · rintro rfl
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · obtain ⟨a, rfl⟩ := (regularBimod.equiv k _).surjective a
      obtain ⟨b, rfl⟩ := (regularBimod.equiv k _).surjective b
      rw [inclusionBimodule.unit_apply, inclusionBimodule.unit_apply] at hab
      exact congrArg _ (Subtype.ext ((inclusionBimodule.equiv _).injective hab))
    · obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv _).surjective x
      exact ⟨regularBimod.equiv k _ ⟨m, Algebra.mem_top⟩, inclusionBimodule.unit_apply _ _⟩

/-- A morphism of the even part is an isomorphism exactly when the underlying map of bimodules
is one. -/
theorem isIso_hom_iff {X Y : EvenBimod N} (f : X ⟶ Y) : IsIso f ↔ IsIso f.hom := by
  constructor
  · rintro ⟨g, h1, h2⟩
    exact ⟨g.hom, congrArg InducedCategory.Hom.hom h1, congrArg InducedCategory.Hom.hom h2⟩
  · rintro ⟨g, h1, h2⟩
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ h1, ObjectProperty.hom_ext _ h2⟩

/-- The unit morphism of the algebra object is an isomorphism exactly when `N` is all of `M`. -/
theorem isIso_one_iff : IsIso η[(EvenBimod.algebra N).X] ↔ N = ⊤ :=
  (isIso_hom_iff N _).trans (isIso_unit_iff N)

/-- The unit morphism of the algebra object is a monomorphism. -/
theorem mono_one : Mono η[(EvenBimod.algebra N).X] := by
  have h : Mono (inclusionBimodule.unit N) := by
    refine (ModuleCat.mono_iff_injective _).2 fun a b hab => ?_
    obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective a
    obtain ⟨b, rfl⟩ := (regularBimod.equiv k N).surjective b
    rw [inclusionBimodule.unit_apply, inclusionBimodule.unit_apply] at hab
    exact congrArg _ (Subtype.ext ((inclusionBimodule.equiv N).injective hab))
  exact (IsEvenBimodule N).ι.mono_of_mono_map h

/-- The multiplication morphism of the algebra object is an epimorphism. -/
theorem epi_mul : Epi μ[(EvenBimod.algebra N).X] := by
  have h : Epi (inclusionBimodule.mul N) := by
    refine (ModuleCat.epi_iff_surjective _).2 fun x => ?_
    obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective x
    exact ⟨_, (inclusionBimodule.mul_tmul N m 1).trans (by rw [_root_.mul_one])⟩
  exact (IsEvenBimodule N).ι.epi_of_epi_map h

/-- The endomorphisms of the algebra object are the ring endomorphisms of `M` that fix `N`: a map
`φ` from `M` to `M` underlies an endomorphism of the algebra object exactly when it is additive
and multiplicative and fixes the elements of `N`. -/
theorem exists_hom_algebra_iff (φ : M → M) :
    (∃ f : EvenBimod.algebra N ⟶ EvenBimod.algebra N, ∀ m : M,
        f.hom.hom.hom (inclusionBimodule.equiv N m) = inclusionBimodule.equiv N (φ m)) ↔
      (∀ m m', φ (m + m') = φ m + φ m') ∧ (∀ m m', φ (m * m') = φ m * φ m') ∧
        ∀ a : N, φ a = a := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg, hone, hmul⟩ : ∃ g : (inclusionBimodule N).toModuleCat ⟶
        (inclusionBimodule N).toModuleCat,
        (∀ m : M, g.hom (inclusionBimodule.equiv N m) = inclusionBimodule.equiv N (φ m)) ∧
        (∀ a : N, g.hom (inclusionBimodule.equiv N a) = inclusionBimodule.equiv N a) ∧
        ∀ m m' : M, g.hom (inclusionBimodule.equiv N (m * m')) =
          (inclusionBimodule.mul N).hom (bimodTensor.tmul (g.hom (inclusionBimodule.equiv N m))
            (g.hom (inclusionBimodule.equiv N m'))) := by
      refine ⟨f.hom.hom, hf, fun a => ?_, fun m m' => ?_⟩
      · exact congrArg (fun t : 𝟙_ (EvenBimod N) ⟶ (EvenBimod.algebra N).X =>
          t.hom.hom (regularBimod.equiv k N a)) (IsMonHom.one_hom f.hom)
      · have h := congrArg (fun t : (EvenBimod.algebra N).X ⊗ (EvenBimod.algebra N).X ⟶
            (EvenBimod.algebra N).X => t.hom.hom
              (bimodTensor.tmul (inclusionBimodule.equiv N m) (inclusionBimodule.equiv N m')))
          (IsMonHom.mul_hom f.hom)
        have h2 := BimodCatB.tensorHom_tmul f.hom.hom f.hom.hom (inclusionBimodule.equiv N m)
          (inclusionBimodule.equiv N m')
        have h3 := inclusionBimodule.mul_tmul N m m'
        exact ((congrArg f.hom.hom.hom h3).symm.trans h).trans
          (congrArg (inclusionBimodule.mul N).hom h2)
    refine ⟨fun m m' => ?_, fun m m' => ?_, fun a => ?_⟩
    · apply (inclusionBimodule.equiv N).injective
      rw [← hg, map_add, map_add, map_add, hg, hg]
    · apply (inclusionBimodule.equiv N).injective
      rw [← hg, hmul, hg, hg, inclusionBimodule.mul_tmul]
    · apply (inclusionBimodule.equiv N).injective
      rw [← hg, hone]
  · rintro ⟨hadd, hmul, hfix⟩
    let F : (inclusionBimodule N).toModuleCat →+ (inclusionBimodule N).toModuleCat :=
      AddMonoidHom.mk' (fun x => inclusionBimodule.equiv N (φ ((inclusionBimodule.equiv N).symm x)))
        (fun x y => by rw [map_add, hadd, map_add])
    have hF : ∀ m : M, F (inclusionBimodule.equiv N m) = inclusionBimodule.equiv N (φ m) :=
      fun m => by
        show inclusionBimodule.equiv N (φ ((inclusionBimodule.equiv N).symm
          (inclusionBimodule.equiv N m))) = _
        rw [AddEquiv.symm_apply_apply]
    let g : (inclusionBimodule N).toModuleCat ⟶ (inclusionBimodule N).toModuleCat :=
      bimodTensor.homOfPure (A := N) (B := N) F (fun a b x => by
        obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective x
        rw [inclusionBimodule.smul_equiv, hF, hF, inclusionBimodule.smul_equiv, hmul, hmul, hfix,
          hfix])
    have hg : ∀ m : M, g.hom (inclusionBimodule.equiv N m) = inclusionBimodule.equiv N (φ m) := hF
    have hone : inclusionBimodule.unit N ≫ g = inclusionBimodule.unit N := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective x
      have h1 : g.hom ((inclusionBimodule.unit N).hom (regularBimod.equiv k N a)) =
          inclusionBimodule.equiv N (a : M) := by
        rw [inclusionBimodule.unit_apply, hg, hfix]
      exact h1
    let g' : inclusionBimodule N ⟶ inclusionBimodule N := g
    have hmul' : inclusionBimodule.mul N ≫ g' = (g' ⊗ₘ g') ≫ inclusionBimodule.mul N := by
      refine bimodTensor.hom_ext (A := N) (B := N) (C := N) (fun x y => ?_)
      obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective x
      obtain ⟨m', rfl⟩ := (inclusionBimodule.equiv N).surjective y
      have h1 : g.hom ((inclusionBimodule.mul N).hom
          (bimodTensor.tmul (inclusionBimodule.equiv N m) (inclusionBimodule.equiv N m'))) =
          inclusionBimodule.equiv N (φ m * φ m') := by
        rw [inclusionBimodule.mul_tmul, hg, hmul]
      have h2 : (inclusionBimodule.mul N).hom ((g' ⊗ₘ g').hom
          (bimodTensor.tmul (inclusionBimodule.equiv N m) (inclusionBimodule.equiv N m'))) =
          inclusionBimodule.equiv N (φ m * φ m') := by
        rw [BimodCatB.tensorHom_tmul]
        exact (congrArg (fun t => (inclusionBimodule.mul N).hom t)
          (congrArg₂ bimodTensor.tmul (hg m) (hg m'))).trans (inclusionBimodule.mul_tmul N _ _)
      exact h1.trans h2.symm
    let G : (EvenBimod.algebra N).X ⟶ (EvenBimod.algebra N).X := ObjectProperty.homMk g'
    have hmon : IsMonHom G := ⟨ObjectProperty.hom_ext _ hone, ObjectProperty.hom_ext _ hmul'⟩
    exact ⟨Mon.Hom.mk G, hg⟩

/-- The algebra object is isomorphic to the trivial algebra object, the unit object with its
canonical multiplication, exactly when `N` is all of `M`. -/
theorem nonempty_algebra_iso_trivial_iff :
    Nonempty (EvenBimod.algebra N ≅ Mon.trivial (EvenBimod N)) ↔ N = ⊤ := by
  rw [← isIso_unit_iff]
  have key : IsIso (default : Mon.trivial (EvenBimod N) ⟶ EvenBimod.algebra N) ↔
      IsIso (inclusionBimodule.unit N) := by
    refine Iff.trans ?_ (isIso_hom_iff N (η[(EvenBimod.algebra N).X]))
    constructor
    · intro h
      exact (inferInstance : IsIso ((Mon.forget (EvenBimod N)).map
        (default : Mon.trivial (EvenBimod N) ⟶ EvenBimod.algebra N)))
    · intro h
      have : IsIso ((Mon.forget (EvenBimod N)).map
        (default : Mon.trivial (EvenBimod N) ⟶ EvenBimod.algebra N)) := h
      exact isIso_of_reflects_iso _ (Mon.forget (EvenBimod N))
  rw [← key]
  constructor
  · rintro ⟨e⟩
    have h1 : e.inv = default := Subsingleton.elim _ _
    exact h1 ▸ inferInstance
  · intro h
    exact ⟨(asIso (default : Mon.trivial (EvenBimod N) ⟶ EvenBimod.algebra N)).symm⟩

/-- If `M` is a simple ring, the algebra object has a morphism of algebra objects to the trivial
algebra object, the unit object, only when `N` is all of `M`: such a morphism is injective and is
left inverse to the inclusion of `N`. -/
theorem nonempty_hom_trivial_iff [IsSimpleRing M] :
    Nonempty (EvenBimod.algebra N ⟶ Mon.trivial (EvenBimod N)) ↔ N = ⊤ := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨F, hF₁, hF₂⟩ : ∃ F : inclusionBimodule N ⟶ 𝟙_ (BimodCatB k N),
        inclusionBimodule.unit N ≫ F = 𝟙 _ ∧
          inclusionBimodule.mul N ≫ F = (F ⊗ₘ F) ≫ (λ_ (𝟙_ (BimodCatB k N))).hom :=
      ⟨f.hom.hom,
        congrArg (fun t : 𝟙_ (EvenBimod N) ⟶ (Mon.trivial (EvenBimod N)).X => t.hom)
          (IsMonHom.one_hom f.hom),
        congrArg (fun t : (EvenBimod.algebra N).X ⊗ (EvenBimod.algebra N).X ⟶
          (Mon.trivial (EvenBimod N)).X => t.hom) (IsMonHom.mul_hom f.hom)⟩
    let g₀ : (inclusionBimodule N).toModuleCat ⟶ regularBimod k N := F
    obtain ⟨g, hg⟩ : ∃ g : M →+ N, ∀ m,
        g₀.hom (inclusionBimodule.equiv N m) = regularBimod.equiv k N (g m) :=
      ⟨AddMonoidHom.mk'
          (fun m => (regularBimod.equiv k N).symm (g₀.hom (inclusionBimodule.equiv N m)))
          (fun m m' => by rw [map_add, map_add, map_add]),
        fun _ => ((regularBimod.equiv k N).apply_symm_apply _).symm⟩
    have hone : ∀ a : N, g a = a := fun a => (regularBimod.equiv k N).injective <|
      (hg a).symm.trans (congrArg (fun t : regularBimod k N ⟶ regularBimod k N =>
        t.hom (regularBimod.equiv k N a)) hF₁)
    have hmul : ∀ m m', g (m * m') = g m * g m' := fun m m' => by
      have h : g₀.hom (inclusionBimodule.equiv N (m * m')) =
          (λ_ (𝟙_ (BimodCatB k N))).hom.hom
            (bimodTensor.tmul (g₀.hom (inclusionBimodule.equiv N m))
              (g₀.hom (inclusionBimodule.equiv N m'))) :=
        ((congrArg g₀.hom (inclusionBimodule.mul_tmul N m m')).symm.trans
          (congrArg (fun t :
              MonoidalCategoryStruct.tensorObj (inclusionBimodule N) (inclusionBimodule N) ⟶
              𝟙_ (BimodCatB k N) =>
            t.hom (bimodTensor.tmul (inclusionBimodule.equiv N m)
              (inclusionBimodule.equiv N m'))) hF₂)).trans
          (congrArg (λ_ (𝟙_ (BimodCatB k N))).hom.hom
            (BimodCatB.tensorHom_tmul F F (inclusionBimodule.equiv N m)
              (inclusionBimodule.equiv N m')))
      have h4 : (λ_ (𝟙_ (BimodCatB k N))).hom.hom
          (bimodTensor.tmul (regularBimod.equiv k N (g m)) (regularBimod.equiv k N (g m'))) =
          regularBimod.equiv k N (g m * g m') :=
        (BimodCatB.leftUnitor_hom_tmul _ (g m) _).trans
          ((regularBimod.smul_equiv (g m) (op 1) (g m')).trans
            (congrArg (regularBimod.equiv k N) (_root_.mul_one _)))
      refine (regularBimod.equiv k N).injective ((hg (m * m')).symm.trans (h.trans ?_))
      rw [hg m, hg m']
      exact h4
    let φ : M →+* N := { g with map_one' := hone 1, map_mul' := hmul }
    have : Nontrivial N := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
    refine Algebra.eq_top_iff.2 fun m => ?_
    have hm : (g m : M) = m := φ.injective (show φ (g m : M) = φ m from hone (g m))
    exact hm ▸ (g m).2
  · intro h
    obtain ⟨e⟩ := (nonempty_algebra_iso_trivial_iff N).2 h
    exact ⟨e.hom⟩

end

/-! ### A crossed product by the group with two elements -/

section

variable {k : Type w} [Field k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- A crossed product by the group with two elements. Let `N` be a simple ring and `u` a unit of
`M` outside `N` that normalises `N`, with `M = N + N u`, and let `G` be the object of the even
part which is `N` with the right action twisted by the conjugation with `u`. Then the underlying
bimodule of the algebra object is the direct sum of the unit object and of `G`. -/
theorem algebra_X_of_normalizing_unit [IsSimpleRing N] (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N) (G : EvenBimod N)
    (hG : G.obj = algBimod (AlgHom.id k N) (conjAlgEquiv N u hu hu' : N →ₐ[k] N)) :
    Nonempty ((EvenBimod.algebra N).X.obj ≅ 𝟙_ (BimodCatB k N) ⊞ G.obj) := by
  obtain ⟨X, hX⟩ := G
  change X = _ at hG
  subst hG
  set σ : N ≃ₐ[k] N := conjAlgEquiv N u hu hu' with hσ
  have hσu : ∀ a : N, (↑u : M) * a = σ a * ↑u := fun a => by
    rw [hσ, conjAlgEquiv_apply, _root_.mul_assoc, Units.inv_mul, _root_.mul_one]
  have htc := EvenPartSanity.isTwistedCentral_inclusionBimodule N σ (↑u : M) hσu
  have hg : ∀ b : N, (twistedHom σ (X := (inclusionBimodule N).toModuleCat) _ htc).hom
      (algBimod.equiv (AlgHom.id k N) (σ : N →ₐ[k] N) b) =
      inclusionBimodule.equiv N ((b : M) * ↑u) := fun b => by
    have h1 := twistedHom_apply σ (X := (inclusionBimodule N).toModuleCat) _ htc b
    have h2 := inclusionBimodule.smul_equiv N b (op 1) (↑u : M)
    rw [MulOpposite.unop_op, OneMemClass.coe_one, _root_.mul_one] at h2
    exact h1.trans h2
  refine nonempty_iso_biprod (inclusionBimodule.unit N)
    (twistedHom σ (X := (inclusionBimodule N).toModuleCat) _ htc) (fun x y h => ?_) fun z => ?_
  · obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective x
    obtain ⟨b, rfl⟩ := (algBimod.equiv (AlgHom.id k N) (σ : N →ₐ[k] N)).surjective y
    have h' : inclusionBimodule.equiv N ((a : M) + b * ↑u) = 0 := by
      rw [map_add, ← hg b]
      exact h
    have h0 : (a : M) + b * ↑u = 0 :=
      (inclusionBimodule.equiv N).injective (h'.trans (map_zero _).symm)
    have hb : (b : M) = 0 := eq_zero_of_add_mul_unit N u hu' hnot a.2 b.2 h0
    have ha : (a : M) = 0 := by rwa [hb, zero_mul, add_zero] at h0
    rw [Subtype.ext (a2 := (0 : N)) ha, Subtype.ext (a2 := (0 : N)) hb, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective z
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec m
    refine ⟨regularBimod.equiv k N ⟨a, ha⟩,
      algBimod.equiv (AlgHom.id k N) (σ : N →ₐ[k] N) ⟨b, hb⟩, ?_⟩
    have h' : inclusionBimodule.equiv N a +
        (twistedHom σ (X := (inclusionBimodule N).toModuleCat) _ htc).hom
          (algBimod.equiv (AlgHom.id k N) (σ : N →ₐ[k] N) ⟨b, hb⟩) =
        inclusionBimodule.equiv N (a + b * ↑u) := by
      rw [hg, map_add]
    exact h'

end

/-! ### The algebra object of a subfactor of finite index -/

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
  (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)

/-- The underlying object of the algebra object of a subfactor `N ≤ M` is the bimodule `M` over
`N`. -/
theorem evenPart_algebra_X_obj : (EvenPart.algebra N M hN hM hNM hfin).X.obj =
    inclusionBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) := rfl

set_option maxSynthPendingDepth 3 in
/-- The algebra object of a subfactor `N ≤ M` is the algebra `M`: its elements are the elements
of `M`, with the two actions of `N` by multiplication; its multiplication morphism sends the
class of `m ⊗ m'` to the product `m * m'`, and its unit morphism sends an element of `N` to
itself. -/
theorem exists_addEquiv_evenPart_algebra :
    ∃ e : M.toSubalgebra ≃+ (EvenPart.algebra N M hN hM hNM hfin).X.obj.toModuleCat,
      (∀ (a b : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (m : M.toSubalgebra),
        (a ⊗ₜ[ℂ] op b) • e m = e (a * m * b)) ∧
      (∀ m m' : M.toSubalgebra,
        (μ[(EvenPart.algebra N M hN hM hNM hfin).X]).hom.hom (bimodTensor.tmul (e m) (e m')) =
          e (m * m')) ∧
      ∀ a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
        (η[(EvenPart.algebra N M hN hM hNM hfin).X]).hom.hom
          (regularBimod.equiv ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) a) = e a :=
  exists_addEquiv_algebra _

/-- The algebra object of a subfactor `N ≤ M` is isomorphic to the trivial algebra object, the
unit object `N`, exactly when `N = M`. -/
theorem evenPart_algebra_iso_trivial_iff :
    Nonempty (EvenPart.algebra N M hN hM hNM hfin ≅ Mon.trivial _) ↔ N = M := by
  refine (nonempty_algebra_iso_trivial_iff
    (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)).trans ⟨fun h => ?_, fun h => ?_⟩
  · refine le_antisymm hNM fun x hx => ?_
    have h' : (⟨x, hx⟩ : M.toSubalgebra) ∈
        Subalgebra.comap M.toSubalgebra.val N.toSubalgebra := h ▸ Algebra.mem_top
    exact h'
  · subst h
    exact eq_top_iff.2 fun x _ => x.2

/-- The algebra object of a subfactor `N ≤ M` has a morphism of algebra objects to the trivial
algebra object, the unit object, exactly when `N = M`: the algebra `M` is simple, so it has no
such augmentation otherwise. -/
theorem evenPart_algebra_hom_trivial_iff :
    Nonempty (EvenPart.algebra N M hN hM hNM hfin ⟶ Mon.trivial _) ↔ N = M := by
  have := hM.isSimpleRing
  refine (nonempty_hom_trivial_iff
    (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)).trans ⟨fun h => ?_, fun h => ?_⟩
  · refine le_antisymm hNM fun x hx => ?_
    have h' : (⟨x, hx⟩ : M.toSubalgebra) ∈
        Subalgebra.comap M.toSubalgebra.val N.toSubalgebra := h ▸ Algebra.mem_top
    exact h'
  · subst h
    exact eq_top_iff.2 fun x _ => x.2

/-- The unit morphism of the algebra object of a subfactor `N ≤ M`, the inclusion of `N` in
`M`, is a monomorphism. -/
theorem mono_evenPart_algebra_one : Mono η[(EvenPart.algebra N M hN hM hNM hfin).X] :=
  mono_one _

/-- The unit morphism of the algebra object of a subfactor `N ≤ M` is an isomorphism exactly
when `N = M`. -/
theorem isIso_evenPart_algebra_one_iff :
    IsIso η[(EvenPart.algebra N M hN hM hNM hfin).X] ↔ N = M := by
  refine (isIso_one_iff
    (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)).trans ⟨fun h => ?_, fun h => ?_⟩
  · refine le_antisymm hNM fun x hx => ?_
    have h' : (⟨x, hx⟩ : M.toSubalgebra) ∈
        Subalgebra.comap M.toSubalgebra.val N.toSubalgebra := h ▸ Algebra.mem_top
    exact h'
  · subst h
    exact eq_top_iff.2 fun x _ => x.2

/-- The multiplication morphism of the algebra object of a subfactor `N ≤ M`, the
multiplication of `M`, is an epimorphism. -/
theorem epi_evenPart_algebra_mul : Epi μ[(EvenPart.algebra N M hN hM hNM hfin).X] :=
  epi_mul _

set_option maxSynthPendingDepth 3 in
/-- The unit morphism of the algebra object of a subfactor `N ≤ M` is the inclusion of `N` in
`M` itself: the elements of the algebra object are the elements of `M`, and the unit morphism
sends an element `a` of `N` to the element `a`. -/
theorem evenPart_algebra_one_apply (a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (x : (EvenPart.algebra N M hN hM hNM hfin).X.obj.toModuleCat) :
    (η[(EvenPart.algebra N M hN hM hNM hfin).X]).hom.hom
        (regularBimod.equiv ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) a) = x ↔
      (regularBimod.equiv ℂ M.toSubalgebra).symm x = (a : M.toSubalgebra) :=
  one_apply _ a x

set_option maxSynthPendingDepth 3 in
/-- The multiplication morphism of the algebra object of a subfactor `N ≤ M` is the
multiplication of `M` itself: for two elements `x` and `y` of the algebra object, which are
elements of `M`, it sends the class of `x ⊗ y` to the product `x * y`. -/
theorem evenPart_algebra_mul_tmul
    (x y : (EvenPart.algebra N M hN hM hNM hfin).X.obj.toModuleCat) :
    (regularBimod.equiv ℂ M.toSubalgebra).symm
        ((μ[(EvenPart.algebra N M hN hM hNM hfin).X]).hom.hom (bimodTensor.tmul x y)) =
      (regularBimod.equiv ℂ M.toSubalgebra).symm x *
        (regularBimod.equiv ℂ M.toSubalgebra).symm y :=
  mul_tmul _ x y

end

/-- The algebra object of the subfactor `N ≤ M` is the sum of the unit object and of an object
of order two: there is an object `X` of the even part such that the even part has the fusion
rules of the group with two elements, with `X` as the element of order two, and the underlying
object of the algebra object is isomorphic to the direct sum of the unit object and of `X`. -/
def IsUnitPlusOrderTwo {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) : Prop :=
  ∃ X : EvenPart N M hN hM hNM hfin, EvenPartSanity.IsOrderTwo _ X ∧
    Nonempty ((EvenPart.algebra N M hN hM hNM hfin).X.obj ≅
      𝟙_ (BimodCatB ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) ⊞ X.obj)

/-- The algebra object of the fixed points of an automorphism of order two. Let `Λ` be a subgroup
of index two of a group `G` such that every nontrivial element of `G` has infinitely many
conjugates under `Λ`, and let `N` be the fixed points of the automorphism of the von Neumann
algebra `M` of `G` that changes the sign of the translations by the elements outside `Λ`. Then
`N ≤ M` is a subfactor of type II₁ of finite index, its algebra object is not the trivial algebra
object, and it is the sum of the unit object and of an object of order two. -/
theorem evenPart_algebra_fixedVN {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ∃ (hN : (GroupVonNeumann.fixedVN Λ).IsIIOneFactor)
      (hM : (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsIIOneFactor)
      (hfin : VonNeumannAlgebra.jonesIndex (GroupVonNeumann.fixedVN Λ)
        (GroupVonNeumann.groupVN (⊤ : Subgroup G)) ≠ ⊤),
      ¬ Nonempty (EvenPart.algebra (GroupVonNeumann.fixedVN Λ)
          (GroupVonNeumann.groupVN (⊤ : Subgroup G)) hN hM (GroupVonNeumann.fixedVN_le Λ) hfin ≅
          Mon.trivial _) ∧
        IsUnitPlusOrderTwo (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G))
          hN hM (GroupVonNeumann.fixedVN_le Λ) hfin := by
  obtain ⟨u, h3, h4, h5, h6, h7⟩ := GroupVonNeumann.exists_unit_comap_fixedVN Λ h2 hg hICC
  have hN := GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC
  have := GroupVonNeumann.isSimpleRing_comap_fixedVN Λ hN
  obtain ⟨X, hX, hX'⟩ := EvenPartSanity.evenBimod_of_normalizing_unit _ u h3 h4 h5 h6 h7
  obtain ⟨hN', hM, hfin, -⟩ := EvenPartSanity.evenPart_fixedVN Λ h2 hg hne hICC
  refine ⟨hN', hM, hfin, ?_, X, hX', algebra_X_of_normalizing_unit _ u h3 h4 h5 h6 X hX⟩
  rw [evenPart_algebra_iso_trivial_iff]
  intro h
  refine h6 ?_
  show ((↑u : (GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra) : _ →L[ℂ] _) ∈
    GroupVonNeumann.fixedVN Λ
  rw [h]
  exact (↑u : (GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra).2

/-- A hyperfinite subfactor of index two and its algebra object. In the von Neumann algebra `M`
of the group of finitary permutations of `ℕ`, which is a hyperfinite factor of type II₁, let `N`
be the fixed points of the automorphism of order two that changes the sign of the translations by
the odd permutations. Then `N` is a factor of type II₁ of index `[M : N] = 2`, and the algebra
object of `N ≤ M` is not the trivial algebra object: its underlying object is the direct sum
of the unit object and of an object of order two of the even part. -/
theorem exists_isHyperfinite_evenPart_algebra :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤), M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        ¬ Nonempty (EvenPart.algebra N M hN hM hNM hfin ≅ Mon.trivial _) ∧
        IsUnitPlusOrderTwo N M hN hM hNM hfin := by
  have h2 : ∀ a b : ↥GroupVonNeumann.finitaryPerm, a ∉ GroupVonNeumann.evenFinitaryPerm →
      b ∉ GroupVonNeumann.evenFinitaryPerm → a * b ∈ GroupVonNeumann.evenFinitaryPerm :=
    fun _ _ ha hb => GroupVonNeumann.mul_mem_evenFinitaryPerm_of_notMem ha hb
  have hg := GroupVonNeumann.swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide)
  obtain ⟨hN, hM, hfin, h⟩ := evenPart_algebra_fixedVN GroupVonNeumann.evenFinitaryPerm h2 hg
    GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm
  exact ⟨GroupVonNeumann.GroupL2 ↥GroupVonNeumann.finitaryPerm, inferInstance, inferInstance,
    inferInstance, GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm,
    GroupVonNeumann.groupVN ⊤, hN, hM, GroupVonNeumann.fixedVN_le _, hfin,
    ⟨fun n => GroupVonNeumann.groupSpan
        ((GroupVonNeumann.permBelow n).subgroupOf GroupVonNeumann.finitaryPerm),
      GroupVonNeumann.groupSpan_subgroupOf_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_subgroupOf_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_top_finitaryPerm⟩,
    VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN _ h2 hg, h⟩

set_option maxSynthPendingDepth 3 in
/-- The algebra object of a hyperfinite subfactor of index two is the algebra `M` itself. There is
a subfactor `N ≤ M` of index two of a hyperfinite factor `M` of type II₁ for which the elements of
the algebra object are the elements of `M`, the unit morphism sends an element `a` of `N` to the
element `a` of `M`, and the multiplication morphism sends the class of `x ⊗ y` to the product
`x * y`. -/
theorem exists_isHyperfinite_evenPart_algebra_mul :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤), M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        (∀ a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          (regularBimod.equiv ℂ M.toSubalgebra).symm
              ((η[(EvenPart.algebra N M hN hM hNM hfin).X]).hom.hom
                (regularBimod.equiv ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) a)) =
            (a : M.toSubalgebra)) ∧
        ∀ x y : (EvenPart.algebra N M hN hM hNM hfin).X.obj.toModuleCat,
          (regularBimod.equiv ℂ M.toSubalgebra).symm
              ((μ[(EvenPart.algebra N M hN hM hNM hfin).X]).hom.hom (bimodTensor.tmul x y)) =
            (regularBimod.equiv ℂ M.toSubalgebra).symm x *
              (regularBimod.equiv ℂ M.toSubalgebra).symm y := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hN, hM, hNM, hfin, h₁, h₂, -⟩ :=
    exists_isHyperfinite_evenPart_algebra
  exact ⟨H, i₁, i₂, i₃, N, M, hN, hM, hNM, hfin, h₁, h₂,
    fun a => (evenPart_algebra_one_apply N M hN hM hNM hfin a _).1 rfl,
    evenPart_algebra_mul_tmul N M hN hM hNM hfin⟩

/-- A hyperfinite subfactor of index two whose algebra object has no morphism of algebra objects
to the trivial algebra object. So the algebra object is not a product with the unit object as a
factor, nor any other algebra object with an augmentation to the unit object. -/
theorem exists_isHyperfinite_evenPart_algebra_isEmpty_hom_trivial :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤), M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        IsEmpty (EvenPart.algebra N M hN hM hNM hfin ⟶ Mon.trivial _) := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hN, hM, hNM, hfin, h₁, h₂, h₃, -⟩ :=
    exists_isHyperfinite_evenPart_algebra
  exact ⟨H, i₁, i₂, i₃, N, M, hN, hM, hNM, hfin, h₁, h₂, not_nonempty_iff.1 fun h =>
    h₃ ((evenPart_algebra_iso_trivial_iff N M hN hM hNM hfin).2
      ((evenPart_algebra_hom_trivial_iff N M hN hM hNM hfin).1 h))⟩

end EvenPartAlgebraSanity

end Subfactor
