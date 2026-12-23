/-
Tests for the automorphisms of the extended surface group induced by mapping classes.
-/
import Canon.Surface.ExtensionAut
import Canon.Lemmas.Surface.PunctureLoop
import Canon.Lemmas.Surface.PuncturedFlatTorus
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Tests for `Surface.Mod.InducesExtensionAut`

Markings exist for every closed oriented surface of positive genus, every puncture and every base
point.  In a marking the relation is closed under products and inverses, every class induces an
automorphism fixing the central generator, as its diffeomorphisms preserve the orientation at
the puncture, and two automorphisms of one class differ by a conjugation, so the relation is the
graph of a homomorphism to the outer automorphisms.  An automorphism of the class of a
diffeomorphism fixing the base point lies, up to a conjugation, over the induced automorphism of
the fundamental group.  On the punctured flat torus the elliptic involution induces an
automorphism inverting the two loops and not the identity, and a shear induces the shear and not
its inverse.  In every positive genus the half turn of the standard surface, with puncture and
base point at fixed points, induces an automorphism, and none that is a conjugation.  In genus
two the identity class induces only conjugations, so it does not induce
the twist of one loop by the central generator, though the twist lies over the identity.
-/

namespace Surface.Mod.InducesExtensionAut

open scoped Manifold ContDiff
open FlatConnection PunctureMarking

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} {Sg : ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g}

/-- Markings exist in every positive genus, over isomorphisms of the fundamental group of the
surface with the surface group. -/
theorem exists_marking (Sg : ClosedOriented S g) (hg : 0 < g) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}),
        LiesOver μ m :=
  exists_liesOver hg Sg.isOfType p q

/-- The identity class induces exactly the conjugations. -/
theorem one_iff {α : SurfaceGroupExtension.centreAut g} :
    Mod.InducesExtensionAut Sg μ 1 α ↔
      ∃ h, (α : MulAut (SurfaceGroupExtension g)) = MulAut.conj h := by
  rw [Mod.InducesExtensionAut, map_one, eq_comm, QuotientGroup.eq_one_iff]
  exact ⟨fun ⟨h, e⟩ => ⟨h, e.symm⟩, fun ⟨h, e⟩ => ⟨h, e.symm⟩⟩

/-- Composition: the product of two classes induces the product, in this order. -/
theorem mul {φ ψ : Mod Sg.orientation ({p} : Set S)} {α β : SurfaceGroupExtension.centreAut g}
    (hφ : Mod.InducesExtensionAut Sg μ φ α) (hψ : Mod.InducesExtensionAut Sg μ ψ β) :
    Mod.InducesExtensionAut Sg μ (φ * ψ) (α * β) := by
  rw [Mod.InducesExtensionAut, map_mul, hφ, hψ]
  rfl

/-- The inverse class induces the inverse automorphism. -/
theorem inv {φ : Mod Sg.orientation ({p} : Set S)} {α : SurfaceGroupExtension.centreAut g}
    (hφ : Mod.InducesExtensionAut Sg μ φ α) : Mod.InducesExtensionAut Sg μ φ⁻¹ α⁻¹ := by
  rw [Mod.InducesExtensionAut, map_inv, hφ]
  rfl

/-- The outer automorphism of a class is well defined: two automorphisms of one class differ by a
conjugation. -/
theorem exists_conj {φ : Mod Sg.orientation ({p} : Set S)}
    {α β : SurfaceGroupExtension.centreAut g} (hα : Mod.InducesExtensionAut Sg μ φ α)
    (hβ : Mod.InducesExtensionAut Sg μ φ β) :
    ∃ h, ∀ x, (β : MulAut (SurfaceGroupExtension g)) x =
      h * (α : MulAut (SurfaceGroupExtension g)) x * h⁻¹ := by
  obtain ⟨h, hh⟩ := one_iff.1 (show Mod.InducesExtensionAut Sg μ 1 (β * α⁻¹) by
    have := mul hβ (inv hα)
    rwa [mul_inv_cancel] at this)
  refine ⟨h, fun x => ?_⟩
  have := DFunLike.congr_fun hh ((α : MulAut (SurfaceGroupExtension g)) x)
  rw [MulAut.conj_apply] at this
  rw [← this]
  exact congrArg _ ((α : MulAut (SurfaceGroupExtension g)).symm_apply_apply x).symm

/-- Conjugations do not change the class that induces an automorphism. -/
theorem conj_mul {φ : Mod Sg.orientation ({p} : Set S)} {α β : SurfaceGroupExtension.centreAut g}
    (h : SurfaceGroupExtension g)
    (hβ : (β : MulAut (SurfaceGroupExtension g)) = MulAut.conj h)
    (hφ : Mod.InducesExtensionAut Sg μ φ α) : Mod.InducesExtensionAut Sg μ φ (β * α) := by
  have := mul (one_iff.2 ⟨h, hβ⟩) hφ
  rwa [one_mul] at this

/-- Every class has an automorphism. -/
theorem exists_mulAut (φ : Mod Sg.orientation ({p} : Set S)) :
    ∃ σ : MulAut (SurfaceGroupExtension g),
      Mod.extensionOuterAction Sg μ φ = QuotientGroup.mk σ :=
  (QuotientGroup.mk_surjective _).imp fun _ h => h.symm

/-- Every class induces an automorphism: a diffeomorphism preserving the orientation at the
puncture fixes the central generator. -/
theorem exists_induces
    {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}
    (hl : LiesOver μ m) (φ : Mod Sg.orientation ({p} : Set S)) :
    ∃ α : SurfaceGroupExtension.centreAut g, Mod.InducesExtensionAut Sg μ φ α := by
  induction φ using QuotientGroup.induction_on with
  | _ f =>
    have : PathConnectedSpace ({p}ᶜ : Set S) :=
      (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
    have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
    have hfp : (f : S ≃ₜ S) p = p := by
      have h : (f : S ≃ₜ S) '' ({p} : Set S) = {p} := f.2.2
      rwa [Set.image_singleton, Set.singleton_eq_singleton_iff] at h
    let γ := PathConnectedSpace.somePath (puncturedHomeo f q) q
    exact ⟨⟨_, congr_puncturedExtensionAut_centre hl Sg.orientation f.2.1.1.1
      (f.2.1.1.2.2 p) hfp (puncturedHomeo f) (fun _ => rfl) γ⟩, diffeoExtensionClass_eq Sg μ f γ⟩

/-- Another marking `μ ⋅ τ` conjugates the action by `τ`, so the choice of the marking changes
nothing but the name of the automorphisms. -/
theorem trans_marking (τ : MulAut (SurfaceGroupExtension g))
    {φ : Mod Sg.orientation ({p} : Set S)} {α β : SurfaceGroupExtension.centreAut g}
    (hβ : (β : MulAut (SurfaceGroupExtension g)) = τ * α * τ⁻¹)
    (hφ : Mod.InducesExtensionAut Sg μ φ α) :
    Mod.InducesExtensionAut Sg (μ.trans τ) φ β := by
  induction φ using QuotientGroup.induction_on with
  | _ f =>
    have : PathConnectedSpace ({p}ᶜ : Set S) :=
      (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
    let γ := PathConnectedSpace.somePath (puncturedHomeo f q) q
    set e := puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ with he
    have hα : (QuotientGroup.mk (MulAut.congr μ e) : OuterMulAut (SurfaceGroupExtension g)) =
        QuotientGroup.mk (α : MulAut (SurfaceGroupExtension g)) :=
      (diffeoExtensionClass_eq Sg μ f γ).symm.trans hφ
    have hcongr : MulAut.congr (μ.trans τ) e = τ * MulAut.congr μ e * τ⁻¹ := MulEquiv.ext fun x => rfl
    change diffeoExtensionClass Sg (μ.trans τ) f = _
    rw [diffeoExtensionClass_eq Sg (μ.trans τ) f γ, ← he, hcongr, hβ, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hα]

/-- An automorphism of the class of a diffeomorphism fixing the base point lies over the induced
automorphism of the fundamental group of the surface, up to a conjugation. -/
theorem covers {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}
    (hl : LiesOver μ m) (f : diffeoGroup Sg.orientation ({p} : Set S))
    (hq : (f : S ≃ₜ S) q = q) {σ : MulAut (SurfaceGroupExtension g)}
    (hσ : Mod.extensionOuterAction Sg μ (QuotientGroup.mk f) = QuotientGroup.mk σ) :
    ∃ δ, ∀ x, SurfaceGroupExtension.toSurfaceGroup g (σ x) =
      δ * m (FundamentalGroup.Concat.map ((f : S ≃ₜ S) : C(S, S)) hq
        (m.symm (SurfaceGroupExtension.toSurfaceGroup g x))) * δ⁻¹ := by
  have hq' : puncturedHomeo f q = q := Subtype.ext hq
  set τ := MulAut.congr μ (puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl)
    ((Path.refl q).cast hq' rfl)) with hτ
  have h : (QuotientGroup.mk τ : OuterMulAut (SurfaceGroupExtension g)) = QuotientGroup.mk σ :=
    (diffeoExtensionClass_eq Sg μ f _).symm.trans hσ
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 h
  refine ⟨SurfaceGroupExtension.toSurfaceGroup g (τ a), fun x => ?_⟩
  have hx : σ x = τ (a * x * a⁻¹) := by
    rw [← MulAut.conj_apply, ha, ← MulAut.mul_apply, mul_inv_cancel_left]
  rw [hx, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
    ← toSurfaceGroup_congr_puncturedExtensionAut hl (puncturedHomeo f) f (fun _ => rfl) hq' hq x]

end Surface.Mod.InducesExtensionAut

namespace Surface.Mod.InducesExtensionAut.Torus

open scoped Manifold ContDiff
open FlatConnection PunctureMarking Manifold
open PuncturedFlatTorus (coord coord_injective puncture baseOff winding)

/-- In genus one `J` is the commutator of the two generators. -/
theorem centre_eq : SurfaceGroupExtension.centre 1 =
    PresentedGroup.of (some (0, 0)) * PresentedGroup.of (some (0, 1)) *
      (PresentedGroup.of (some (0, 0)))⁻¹ * (PresentedGroup.of (some (0, 1)))⁻¹ := by
  rw [← freeToExtension_word, show FreeGroup.mk (surfaceWord 1) =
    FreeGroup.of ((0 : Fin 1), (0 : Fin 2)) * FreeGroup.of (0, 1) * (FreeGroup.of (0, 0))⁻¹ *
      (FreeGroup.of (0, 1))⁻¹ from rfl]
  simp only [freeToExtension, map_mul, map_inv, FreeGroup.lift_apply_of]

/-- The commutator of two elements depends only on their images in the surface group. -/
theorem commutator_congr {u u' v v' : SurfaceGroupExtension 1}
    (hu : SurfaceGroupExtension.toSurfaceGroup 1 u = SurfaceGroupExtension.toSurfaceGroup 1 u')
    (hv : SurfaceGroupExtension.toSurfaceGroup 1 v = SurfaceGroupExtension.toSurfaceGroup 1 v') :
    u * v * u⁻¹ * v⁻¹ = u' * v' * u'⁻¹ * v'⁻¹ := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.center (SurfaceGroupExtension 1), u = u' * z :=
    ⟨u'⁻¹ * u, ker_toSurfaceGroup_le_center 1
      (by rw [MonoidHom.mem_ker, map_mul, map_inv, hu, inv_mul_cancel]), by group⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ Subgroup.center (SurfaceGroupExtension 1), v = v' * w :=
    ⟨v'⁻¹ * v, ker_toSurfaceGroup_le_center 1
      (by rw [MonoidHom.mem_ker, map_mul, map_inv, hv, inv_mul_cancel]), by group⟩
  have hz' : ∀ x, x * z = z * x := fun x => Subgroup.mem_center_iff.1 hz x
  have hw' : ∀ x, x * w = w * x := fun x => Subgroup.mem_center_iff.1 hw x
  calc u' * z * (v' * w) * (u' * z)⁻¹ * (v' * w)⁻¹
      = u' * (z * v') * w * z⁻¹ * u'⁻¹ * (w⁻¹ * v'⁻¹) := by group
    _ = u' * v' * (z * w * z⁻¹) * u'⁻¹ * (w⁻¹ * v'⁻¹) := by rw [← hz']; group
    _ = u' * v' * (w * u'⁻¹) * w⁻¹ * v'⁻¹ := by rw [← hz' w]; group
    _ = u' * v' * u'⁻¹ * v'⁻¹ := by rw [← hw']; group

variable {μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1}
  {m : FundamentalGroup.Concat (FlatTorus 2) baseOff.1 ≃*
    PresentedGroup {FreeGroup.mk (surfaceWord 1)}}

/-- Elements with the same winding numbers have one image in the surface group. -/
theorem toSurfaceGroup_eq_of_winding {u v : SurfaceGroupExtension 1}
    (h : winding m u = winding m v) :
    SurfaceGroupExtension.toSurfaceGroup 1 u = SurfaceGroupExtension.toSurfaceGroup 1 v :=
  m.symm.injective (coord_injective h)

/-- Every pair of winding numbers occurs. -/
theorem exists_winding_eq (i j : ℤ) :
    ∃ x, winding m x = (Multiplicative.ofAdd i, Multiplicative.ofAdd j) := by
  obtain ⟨y, hy⟩ := PuncturedFlatTorus.exists_coord_eq i j
  have hs : Function.Surjective (SurfaceGroupExtension.toSurfaceGroup 1) := fun z => by
    induction z using QuotientGroup.induction_on with
    | _ w =>
      refine ⟨freeToExtension 1 w, ?_⟩
      have h : (SurfaceGroupExtension.toSurfaceGroup 1).comp (freeToExtension 1) =
          PresentedGroup.mk _ := FreeGroup.ext_hom _ _ fun x => by
        simp only [MonoidHom.comp_apply, freeToExtension, FreeGroup.lift_apply_of,
          SurfaceGroupExtension.toSurfaceGroup, PresentedGroup.toGroup.of, Option.elim_some]
        rfl
      exact DFunLike.congr_fun h w
  obtain ⟨x, hx⟩ := hs (m y)
  refine ⟨x, ?_⟩
  change coord (m.symm _) = _
  rw [hx]
  exact (congrArg coord (m.symm_apply_apply y)).trans hy

/-- An automorphism that fixes the commutator of two elements whose winding numbers are a basis
fixes `J`. -/
theorem centre_fixed {σ : MulAut (SurfaceGroupExtension 1)} {u v : SurfaceGroupExtension 1}
    (hu : winding m u = (Multiplicative.ofAdd 1, 1)) (hv : winding m v = (1, Multiplicative.ofAdd 1))
    (h : σ (u * v * u⁻¹ * v⁻¹) = u * v * u⁻¹ * v⁻¹) :
    σ (SurfaceGroupExtension.centre 1) = SurfaceGroupExtension.centre 1 := by
  set c := u * v * u⁻¹ * v⁻¹ with hc
  have hcz : c ∈ Subgroup.center (SurfaceGroupExtension 1) := by
    refine ker_toSurfaceGroup_le_center 1 ((toSurfaceGroup_eq_of_winding (m := m) (v := 1) ?_).trans
      (map_one _))
    simp [hc, hu, hv]
  have : (Subgroup.zpowers c).Normal := ⟨fun x hx y => by
    rw [Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le.2 hcz) hx) y, mul_assoc, mul_inv_cancel,
      mul_one]
    exact hx⟩
  let π := QuotientGroup.mk' (Subgroup.zpowers c)
  have huv : Commute (π u) (π v) := by
    have h1 : π c = 1 := (QuotientGroup.eq_one_iff c).2 (Subgroup.mem_zpowers c)
    simp only [hc, map_mul, map_inv, mul_inv_eq_one] at h1
    exact mul_inv_eq_iff_eq_mul.1 h1
  have hgen : ∀ x, ∃ i j : ℤ, SurfaceGroupExtension.toSurfaceGroup 1 x =
      SurfaceGroupExtension.toSurfaceGroup 1 (u ^ i * v ^ j) := fun x =>
    ⟨(winding m x).1.toAdd, (winding m x).2.toAdd, toSurfaceGroup_eq_of_winding <| by
      rw [map_mul, map_zpow, map_zpow, hu, hv]
      ext <;> simp [← ofAdd_zsmul]⟩
  obtain ⟨i, j, hij⟩ := hgen (PresentedGroup.of (some (0, 0)))
  obtain ⟨k, l, hkl⟩ := hgen (PresentedGroup.of (some (0, 1)))
  have hJ : SurfaceGroupExtension.centre 1 ∈ Subgroup.zpowers c := by
    rw [centre_eq, commutator_congr hij hkl, ← QuotientGroup.eq_one_iff]
    change π _ = 1
    have hcomm : Commute (π u ^ i * π v ^ j) (π u ^ k * π v ^ l) :=
      (((Commute.refl (π u)).zpow_zpow i k).mul_right (huv.zpow_zpow i l)).mul_left
        ((huv.symm.zpow_zpow j k).mul_right ((Commute.refl (π v)).zpow_zpow j l))
    simp only [map_mul, map_inv, map_zpow]
    rw [hcomm.eq]
    group
  obtain ⟨N, hN⟩ := Subgroup.mem_zpowers_iff.1 hJ
  rw [← hN, map_zpow, h]

/-- Markings exist on the punctured flat torus. -/
theorem exists_marking :
    ∃ (μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1) (m : _),
      LiesOver μ m :=
  InducesExtensionAut.exists_marking flatTorusClosedOriented one_pos puncture baseOff

/-- The automorphisms of the class of a diffeomorphism fixing both points act on winding numbers as
the diffeomorphism does. -/
theorem winding_eq (hl : LiesOver μ m)
    (f : diffeoGroup flatTorusClosedOriented.orientation ({puncture} : Set (FlatTorus 2)))
    (hq : (f : FlatTorus 2 ≃ₜ FlatTorus 2) baseOff.1 = baseOff.1)
    {σ : MulAut (SurfaceGroupExtension 1)}
    (hσ : Mod.extensionOuterAction flatTorusClosedOriented μ (QuotientGroup.mk f) =
      QuotientGroup.mk σ) (x : SurfaceGroupExtension 1) :
    winding m (σ x) = coord (FundamentalGroup.Concat.map
      ((f : FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)) hq
        (m.symm (SurfaceGroupExtension.toSurfaceGroup 1 x))) := by
  obtain ⟨δ, hδ⟩ := InducesExtensionAut.covers hl f hq hσ
  change coord (m.symm (SurfaceGroupExtension.toSurfaceGroup 1 (σ x))) = _
  rw [hδ, map_mul, map_mul, map_inv]
  refine ((map_mul coord _ _).trans (congrArg₂ _ (map_mul coord _ _) (map_inv coord _))).trans ?_
  refine (mul_inv_cancel_comm _ _).trans ?_
  exact congrArg coord (m.symm_apply_apply _)

/-- Value.  On the punctured flat torus the class of `q ↦ -q` induces, in every marking, an
automorphism of the extension that negates both winding numbers, and not the identity. -/
theorem flatNeg_induces_inversion :
    (∃ (μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1) (m : _),
      LiesOver μ m) ∧
    ∀ (μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1) (m : _),
      LiesOver μ m →
        ¬ Mod.InducesExtensionAut flatTorusClosedOriented μ
            (QuotientGroup.mk PuncturedFlatTorus.neg) 1 ∧
          ∃ α : SurfaceGroupExtension.centreAut 1,
            Mod.InducesExtensionAut flatTorusClosedOriented μ
              (QuotientGroup.mk PuncturedFlatTorus.neg) α ∧
            ∀ x, winding m ((α : MulAut (SurfaceGroupExtension 1)) x) = (winding m x)⁻¹ := by
  refine ⟨exists_marking, fun μ m hl => ?_⟩
  have hw : ∀ σ, Mod.extensionOuterAction flatTorusClosedOriented μ
      (QuotientGroup.mk PuncturedFlatTorus.neg) = QuotientGroup.mk σ →
      ∀ x, winding m (σ x) = (winding m x)⁻¹ := fun σ hσ x =>
    (winding_eq hl _ FlatTorusNeg.flatSL_neg_one_base hσ x).trans
      (PuncturedFlatTorus.coord_map_neg _)
  obtain ⟨u, hu⟩ := exists_winding_eq (m := m) 1 0
  obtain ⟨v, hv⟩ := exists_winding_eq (m := m) 0 1
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := hw _ h u
    rw [show ((1 : SurfaceGroupExtension.centreAut 1) : MulAut (SurfaceGroupExtension 1)) u = u
      from rfl, hu] at h1
    exact absurd (congrArg (fun z => z.1.toAdd) h1) (by simp)
  · obtain ⟨σ, hσ⟩ := InducesExtensionAut.exists_mulAut (Sg := flatTorusClosedOriented) (μ := μ)
      (QuotientGroup.mk PuncturedFlatTorus.neg)
    have hfix : σ (SurfaceGroupExtension.centre 1) = SurfaceGroupExtension.centre 1 := by
      refine centre_fixed (m := m) hu hv ?_
      simp only [map_mul, map_inv]
      rw [commutator_congr (toSurfaceGroup_eq_of_winding (m := m) (v := u⁻¹)
        (by rw [hw σ hσ, map_inv])) (toSurfaceGroup_eq_of_winding (m := m) (v := v⁻¹)
        (by rw [hw σ hσ, map_inv]))]
      have hc : u * v * u⁻¹ * v⁻¹ ∈ Subgroup.center (SurfaceGroupExtension 1) := by
        refine ker_toSurfaceGroup_le_center 1
          ((toSurfaceGroup_eq_of_winding (m := m) (v := 1) ?_).trans (map_one _))
        simp [mul_assoc]
      have hc' := Subgroup.mem_center_iff.1 hc (v * u)⁻¹
      calc u⁻¹ * v⁻¹ * u⁻¹⁻¹ * v⁻¹⁻¹ = (v * u)⁻¹ * (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
        _ = u * v * u⁻¹ * v⁻¹ := by rw [hc']; group
    exact ⟨⟨σ, hfix⟩, hσ, hw σ hσ⟩

/-- Value, fixing the variance.  The class of the matrix with rows `(1, 1)` and `(0, 1)`, which
sends the second loop to the sum of both, induces the shear of winding numbers `(i, j) ↦ (i + j, j)`
and not its inverse. -/
theorem flatShear_induces_shear :
    ∀ (μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1) (m : _),
      LiesOver μ m →
        ∃ α : SurfaceGroupExtension.centreAut 1,
          Mod.InducesExtensionAut flatTorusClosedOriented μ
            (QuotientGroup.mk (PuncturedFlatTorus.shear 1)) α ∧
          ∀ x, winding m ((α : MulAut (SurfaceGroupExtension 1)) x) =
            ((winding m x).1 * (winding m x).2, (winding m x).2) := by
  intro μ m hl
  obtain ⟨u, hu⟩ := exists_winding_eq (m := m) 1 0
  obtain ⟨v, hv⟩ := exists_winding_eq (m := m) 0 1
  obtain ⟨σ, hσ⟩ := InducesExtensionAut.exists_mulAut (Sg := flatTorusClosedOriented) (μ := μ)
    (QuotientGroup.mk (PuncturedFlatTorus.shear 1))
  have hw : ∀ x, winding m (σ x) = ((winding m x).1 * (winding m x).2, (winding m x).2) := fun x =>
    (winding_eq hl _ (FlatTorusShear.flatSL_shear_base 1) hσ x).trans
      ((PuncturedFlatTorus.coord_map_shear 1 _).trans (by rw [zpow_one]; rfl))
  have hfix : σ (SurfaceGroupExtension.centre 1) = SurfaceGroupExtension.centre 1 := by
    refine centre_fixed (m := m) hu hv ?_
    simp only [map_mul, map_inv]
    rw [commutator_congr (toSurfaceGroup_eq_of_winding (m := m) (v := u)
      (by rw [hw, hu]; simp)) (toSurfaceGroup_eq_of_winding (m := m) (v := v * u)
      (by rw [hw, map_mul, hu, hv]; simp))]
    group
  exact ⟨⟨σ, hfix⟩, hσ, hw⟩

end Surface.Mod.InducesExtensionAut.Torus

namespace Surface.Mod.InducesExtensionAut.GenusTwo

open FlatConnection SurfaceGroupExtension
open scoped MatrixGroups

/-- The central generator commutes with every generator of the extension. -/
theorem commute_centre_of (x : Fin 2 × Fin 2) :
    Commute (centre 2) (PresentedGroup.of (some x)) := by
  have hmem : FreeGroup.of none * FreeGroup.of (some x) * (FreeGroup.of none)⁻¹ *
      (FreeGroup.of (some x))⁻¹ ∈ surfaceExtensionRels 2 := Set.mem_insert_of_mem _ ⟨x, rfl⟩
  have h := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul] at h
  exact h

/-- The images of the generators under the twist by the `e`-th power of the central generator
along the first loop. -/
def twistGen (e : ℤ) (o : Option (Fin 2 × Fin 2)) : SurfaceGroupExtension 2 :=
  o.elim (centre 2) fun x =>
    PresentedGroup.of (some x) * if x = (0, 0) then centre 2 ^ e else 1

/-- A twist respects the relators. -/
theorem twistGen_rels (e : ℤ) :
    ∀ r ∈ surfaceExtensionRels 2, FreeGroup.lift (twistGen e) r = 1 := by
  have hb : ∀ x, Commute (centre 2 ^ e) (PresentedGroup.of (some x)) := fun x =>
    (commute_centre_of x).zpow_left e
  rintro r (rfl | ⟨x, rfl⟩)
  · have hc := PresentedGroup.one_of_mem (Set.mem_insert
      (FreeGroup.map some (FreeGroup.mk (surfaceWord 2)) * (FreeGroup.of none)⁻¹)
      (Set.range fun x => FreeGroup.of none * FreeGroup.of (some x) * (FreeGroup.of none)⁻¹ *
        (FreeGroup.of (some x))⁻¹))
    change PresentedGroup.mk (surfaceExtensionRels 2) _ = 1 at hc
    simp only [surfaceWord, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, FreeGroup.map.mk, List.map_cons,
      map_mul, map_inv, FreeGroup.lift_mk, List.prod_cons, List.prod_nil, mul_one, cond,
      twistGen, FreeGroup.lift_apply_of, Option.elim_some, Option.elim_none, List.cons_append,
      List.nil_append, Fin.succ_zero_eq_one, Prod.mk.injEq, and_true, and_false, one_ne_zero,
      ↓reduceIte] at hc ⊢
    rw [← hc]
    simp only [mul_inv_rev, mul_assoc]
    rw [← mul_assoc (centre 2 ^ e) (PresentedGroup.of (some (0, 1))), (hb (0, 1)).eq, mul_assoc,
      mul_inv_cancel_left]
    rfl
  · have hx : Commute (centre 2) (twistGen e (some x)) := by
      simp only [twistGen, Option.elim_some]
      split
      · exact (commute_centre_of x).mul_right ((Commute.refl _).zpow_right e)
      · exact (commute_centre_of x).mul_right (Commute.one_right _)
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    change centre 2 * twistGen e (some x) * (centre 2)⁻¹ * _ = 1
    rw [hx.eq, mul_inv_cancel_right, mul_inv_cancel]

/-- In genus two some automorphism over the identity of the surface group is no conjugation, so a
mapping class induces automorphisms in different outer classes of the extension. -/
theorem exists_covers_id_not_inner : ∃ α : centreAut 2,
    (∀ x, toSurfaceGroup 2 ((α : MulAut (SurfaceGroupExtension 2)) x) = toSurfaceGroup 2 x) ∧
      ∀ h, (α : MulAut (SurfaceGroupExtension 2)) ≠ MulAut.conj h := by
  let T (e : ℤ) : SurfaceGroupExtension 2 →* SurfaceGroupExtension 2 :=
    PresentedGroup.toGroup (twistGen_rels e)
  have hT : ∀ e, (T (-e)).comp (T e) = MonoidHom.id _ := fun e => by
    refine PresentedGroup.ext fun o => ?_
    rcases o with - | x
    · simp [T, twistGen, centre]
    · rcases eq_or_ne x (0, 0) with rfl | hx <;>
        simp [T, twistGen, centre, map_zpow, *]
  let α : MulAut (SurfaceGroupExtension 2) :=
    MonoidHom.toMulEquiv (T 1) (T (-1)) (hT 1) (by simpa using hT (-1))
  refine ⟨⟨α, ?_⟩, fun x => ?_, fun h hh => ?_⟩
  · rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    exact PresentedGroup.toGroup.of (x := none) (twistGen_rels 1)
  · refine DFunLike.congr_fun (f := (toSurfaceGroup 2).comp (T 1)) ?_ x
    refine PresentedGroup.ext fun o => ?_
    rcases o with - | x
    · simp [T, twistGen, toSurfaceGroup, centre]
    · simp only [T, MonoidHom.comp_apply, PresentedGroup.toGroup.of, twistGen, Option.elim_some]
      split <;> simp [toSurfaceGroup, centre]
  let M (o : Option (Fin 2 × Fin 2)) : SL(2, ZMod 3) :=
    o.elim (-1) fun x =>
      if x = (0, 0) then ⟨!![0, -1; 1, 0], by decide⟩
      else if x = (0, 1) then ⟨!![1, 1; 1, -1], by decide⟩
      else if x = (1, 0) then ⟨!![1, 1; 0, 1], by decide⟩ else 1
  have hM : ∀ r ∈ surfaceExtensionRels 2, FreeGroup.lift M r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · decide
    · revert x
      decide
  let ψ : SurfaceGroupExtension 2 →* SL(2, ZMod 3) := PresentedGroup.toGroup hM
  have key : ∀ o, ψ h * M o * (ψ h)⁻¹ = ψ (twistGen 1 o) := fun o => by
    have h₁ := congrArg (fun β : MulAut _ => ψ (β (PresentedGroup.of o))) hh
    simpa [α, T, ψ, MulAut.conj_apply] using h₁.symm
  have hnone : ∀ A : SL(2, ZMod 3), ¬ (A * M (some (0, 0)) = -M (some (0, 0)) * A ∧
      A * M (some (0, 1)) = M (some (0, 1)) * A ∧
      A * M (some (1, 0)) = M (some (1, 0)) * A) := by
    decide
  refine hnone (ψ h) ⟨?_, ?_, ?_⟩
  all_goals rw [← mul_inv_eq_iff_eq_mul, key]
  all_goals simp [twistGen, ψ, M, centre]
  all_goals first | rfl | decide

open scoped Manifold ContDiff in
/-- Non-example on the standard surface of genus two: in every marking the twist of one loop by
the central generator lies over the identity of the surface group and is not induced by the
identity class, and markings exist. -/
theorem twist_not_induced : ∀ (Sg : ClosedOriented (standard 2) 2) (p : standard 2)
    (q : ({p}ᶜ : Set (standard 2))),
    Nonempty (PuncturedExtension p q ≃* SurfaceGroupExtension 2) ∧
      ∀ μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2, ∃ α : centreAut 2,
        (∀ x, toSurfaceGroup 2 ((α : MulAut (SurfaceGroupExtension 2)) x) = toSurfaceGroup 2 x) ∧
          ¬ Mod.InducesExtensionAut Sg μ 1 α := by
  intro Sg p q
  obtain ⟨μ, -⟩ := InducesExtensionAut.exists_marking Sg (by norm_num) p q
  refine ⟨⟨μ⟩, fun μ => ?_⟩
  obtain ⟨α, hα, hα'⟩ := exists_covers_id_not_inner
  exact ⟨α, hα, fun h => (InducesExtensionAut.one_iff.1 h).elim hα'⟩

end Surface.Mod.InducesExtensionAut.GenusTwo

namespace Surface.Mod.InducesExtensionAut.HalfTurn

open FlatConnection PunctureMarking
open scoped Manifold ContDiff

/-- The map to the surface group is onto. -/
theorem toSurfaceGroup_surjective (g : ℕ) :
    Function.Surjective (SurfaceGroupExtension.toSurfaceGroup g) := fun z => by
  induction z using QuotientGroup.induction_on with
  | _ w =>
    refine ⟨freeToExtension g w, ?_⟩
    have h : (SurfaceGroupExtension.toSurfaceGroup g).comp (freeToExtension g) =
        PresentedGroup.mk _ := FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.comp_apply, freeToExtension, FreeGroup.lift_apply_of,
        SurfaceGroupExtension.toSurfaceGroup, PresentedGroup.toGroup.of, Option.elim_some]
      rfl
    exact DFunLike.congr_fun h w

variable {X : Type*} [TopologicalSpace X]

/-- The winding number of a loop under a map to the circle. -/
noncomputable def circleClass (A : C(X, Circle)) (x : X) : FundamentalGroup X x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (A x)).toMonoidHom.comp (FundamentalGroup.map A x)

theorem circleClass_congr {A B : C(X, Circle)} (h : A = B) (x : X) (γ : FundamentalGroup X x) :
    circleClass A x γ = circleClass B x γ := by subst h; rfl

theorem circleClass_comp {Y : Type*} [TopologicalSpace Y] (A : C(Y, Circle)) (f : C(X, Y))
    {x : X} {y : Y} (h : f x = y) (γ : FundamentalGroup X x) :
    circleClass A y (FundamentalGroup.mapOfEq f h γ) = circleClass (A.comp f) x γ := by
  subst h
  rw [FundamentalGroup.mapOfEq_apply]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  show circleClass A _ (FundamentalGroup.map f x γ) = _
  simp only [circleClass, MonoidHom.comp_apply, FundamentalGroup.map_comp_apply]
  rfl

variable {g : ℕ} (i : Fin g)

/-- The angle round a hole after the half turn is the opposite angle. -/
theorem holeAngle_comp_halfTurn :
    (holeAngle g i).comp (standardHalfTurn g : C(standard g, standard g)) =
      (holeAngle g i)⁻¹ := by
  have hv : ∀ x, holeVector g i (standardHalfTurn g x) =
      (starRingEnd ℂ) (holeVector g i x) := fun x => by
    apply Complex.ext <;> simp [holeVector, standardHalfTurn_val]
  ext x : 1
  apply Circle.ext
  rw [ContinuousMap.inv_apply, Circle.coe_inv_eq_conj]
  show holeVector g i (standardHalfTurn g x) / (‖holeVector g i (standardHalfTurn g x)‖ : ℂ) =
    (starRingEnd ℂ) (holeVector g i x / (‖holeVector g i x‖ : ℂ))
  rw [hv, Complex.norm_conj, map_div₀, Complex.conj_ofReal]

/-- The puncture: the point where the axis meets the `i`-th hole on the left. -/
noncomputable abbrev puncture : standard g := holeLoop g i (-1)

/-- The base point: the point where the axis meets the `i`-th hole on the right. -/
noncomputable def baseOff : ({puncture i}ᶜ : Set (standard g)) :=
  ⟨holeLoop g i 1, fun h => by
    have h' := congrArg (Subtype.val) (holeLoop_injective g i h)
    simp at h'
    norm_num at h'⟩

theorem halfTurn_puncture : standardHalfTurn g (puncture i) = puncture i := by
  rw [standardHalfTurn_holeLoop, show (-1 : Circle)⁻¹ = -1 from Circle.ext (by simp)]

theorem halfTurn_baseOff : standardHalfTurn g (baseOff i : standard g) = baseOff i := by
  show standardHalfTurn g (holeLoop g i 1) = holeLoop g i 1
  rw [standardHalfTurn_holeLoop, inv_one]

/-- The half turn as a diffeomorphism fixing the puncture. -/
noncomputable def halfTurn : diffeoGroup (standardOrientation g) ({puncture i} : Set (standard g)) :=
  ⟨standardHalfTurn g,
    ⟨⟨contMDiff_standardHalfTurn g, contMDiff_standardHalfTurn_symm g,
      preserves_standardHalfTurn g⟩, fun x hx => by
        rw [boundary_standard] at hx
        exact absurd hx (Set.notMem_empty x)⟩,
    by
      show standardHalfTurn g '' {puncture i} = {puncture i}
      rw [Set.image_singleton, halfTurn_puncture]⟩

/-- In every positive genus the class of the half turn induces an automorphism, and none that is a
conjugation, in any marking over the surface group, and such markings exist. -/
theorem halfTurn_not_inner :
    (∃ (μ : PuncturedExtension (puncture i) (baseOff i) ≃* SurfaceGroupExtension g)
      (m : FundamentalGroup.Concat (standard g) (baseOff i).1 ≃*
        PresentedGroup {FreeGroup.mk (surfaceWord g)}), LiesOver μ m) ∧
    ∀ (μ : PuncturedExtension (puncture i) (baseOff i) ≃* SurfaceGroupExtension g)
      (m : FundamentalGroup.Concat (standard g) (baseOff i).1 ≃*
        PresentedGroup {FreeGroup.mk (surfaceWord g)}), LiesOver μ m →
      (∃ α : SurfaceGroupExtension.centreAut g,
        Mod.InducesExtensionAut (Hyperelliptic.standardClosedOriented g) μ
          (QuotientGroup.mk (halfTurn i)) α) ∧
      ∀ α : SurfaceGroupExtension.centreAut g,
        Mod.InducesExtensionAut (Hyperelliptic.standardClosedOriented g) μ
          (QuotientGroup.mk (halfTurn i)) α →
        ∀ h, (α : MulAut (SurfaceGroupExtension g)) ≠ MulAut.conj h := by
  refine ⟨InducesExtensionAut.exists_marking (Hyperelliptic.standardClosedOriented g) i.pos _ _,
    fun μ m hl => ⟨InducesExtensionAut.exists_induces
      (Sg := Hyperelliptic.standardClosedOriented g) hl (QuotientGroup.mk (halfTurn i)),
      fun α hα h he => ?_⟩⟩
  obtain ⟨δ, hδ⟩ := InducesExtensionAut.covers
    (Sg := Hyperelliptic.standardClosedOriented g) hl (halfTurn i) (halfTurn_baseOff i) hα
  let χ : FundamentalGroup (standard g) (baseOff i).1 →* Multiplicative ℤ :=
    circleClass (holeAngle g i) _
  obtain ⟨γ, hγ⟩ : ∃ γ, χ γ = Multiplicative.ofAdd 1 := by
    refine ⟨FundamentalGroup.mapOfEq (holeLoop g i) rfl
      ((Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1)), ?_⟩
    refine (circleClass_comp (holeAngle g i) (holeLoop g i) rfl _).trans ?_
    rw [circleClass_congr (B := ContinuousMap.id Circle)
      (ContinuousMap.ext (holeAngle_holeLoop g i))]
    simp only [circleClass, ContinuousMap.id_apply]
    refine (congrArg (Circle.fundamentalGroupEquiv 1) ?_).trans (MulEquiv.apply_symm_apply _ _)
    induction (Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1) using Quotient.inductionOn
    rfl
  obtain ⟨x, hx⟩ := toSurfaceGroup_surjective g (m (MulOpposite.op γ))
  have hx' := hδ x
  rw [he, MulAut.conj_apply, map_mul, map_mul, map_inv, hx, m.symm_apply_apply] at hx'
  have h' := congrArg (fun z => χ (m.symm z).unop) hx'
  simp only [map_mul, map_inv, m.symm_apply_apply, MulOpposite.unop_mul, MulOpposite.unop_inv,
    MulOpposite.unop_op, mul_left_comm (χ _)⁻¹, inv_mul_cancel, mul_one] at h'
  rw [hγ] at h'
  have hflip : χ (FundamentalGroup.Concat.map
      (standardHalfTurn g : C(standard g, standard g)) (halfTurn_baseOff i)
      (MulOpposite.op γ)).unop = (χ γ)⁻¹ := by
    refine (circleClass_comp (holeAngle g i) (standardHalfTurn g : C(standard g, standard g))
      (halfTurn_baseOff i) γ).trans ?_
    rw [circleClass_congr (holeAngle_comp_halfTurn i)]
    exact Circle.fundamentalGroupEquiv_map_inv' _ _ _
  rw [hγ] at hflip
  have h2 := h'.trans (by simpa [halfTurn] using hflip)
  exact absurd (congrArg Multiplicative.toAdd h2) (by norm_num)

end Surface.Mod.InducesExtensionAut.HalfTurn
