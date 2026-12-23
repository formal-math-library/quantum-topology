import Canon.Topology.Homotopy.HomotopyExtension
import Canon.Topology.Homotopy.HCofibration
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

universe u

open unitInterval

namespace HomotopyExtension.Sanity

variable {X : Type u} [TopologicalSpace X]

/-- Agreement (Hatcher's ⸢equivalently⸣): `(X, A)` has the homotopy extension property iff the
inclusion `A → X` is an h-cofibration, i.e. maps `X × {0} → Y` and `A × I → Y` agreeing on
`A × {0}` extend to `X × I`. Catches an extension not required to start at `f₀` or not required
to extend the given homotopy.
Catalogue: ht-def-homotopy-extension-property. -/
theorem hasHomotopyExtensionProperty_iff_isHCofibration (A : Set X) :
    A.HasHomotopyExtensionProperty ↔ ((ContinuousMap.id X).restrict A).IsHCofibration := by
  constructor
  · intro h Y _ φ H hH
    obtain ⟨g₁, G, hG⟩ := h Y φ (H.comp ⟨fun a ↦ (a, 1), continuous_id.prodMk continuous_const⟩)
      { toContinuousMap := H.comp ContinuousMap.prodSwap
        map_zero_left := fun a ↦ hH a
        map_one_left := fun _ ↦ rfl }
    exact ⟨G.onCylinder, fun x ↦ G.apply_zero x, fun a t ↦ hG t a⟩
  · intro h Y _ f₀ f₁ F
    obtain ⟨H', h0, hA⟩ := h Y f₀ F.onCylinder fun a ↦ F.apply_zero a
    exact ⟨H'.comp ⟨fun x ↦ (x, 1), continuous_id.prodMk continuous_const⟩,
      { toContinuousMap := H'.comp ContinuousMap.prodSwap
        map_zero_left := h0
        map_one_left := fun _ ↦ rfl }, fun t a ↦ hA a t⟩

/-- `(X, ∅)` has the homotopy extension property (the constant homotopy extends).
Catalogue: ht-def-homotopy-extension-property. -/
theorem hasHomotopyExtensionProperty_empty : (∅ : Set X).HasHomotopyExtensionProperty :=
  fun _ _ f₀ _ _ ↦ ⟨f₀, .refl f₀, fun _ a ↦ a.2.elim⟩

/-- Degenerate case: `(X, X)` has the homotopy extension property (the homotopy is its own
extension). Catches an extension required to start at the wrong end.
Catalogue: ht-def-homotopy-extension-property. -/
theorem hasHomotopyExtensionProperty_univ : (Set.univ : Set X).HasHomotopyExtensionProperty := by
  intro Y _ f₀ f₁ F
  exact ⟨f₁.comp ⟨fun x ↦ ⟨x, trivial⟩, continuous_id.subtype_mk _⟩,
    { toContinuousMap := F.toContinuousMap.comp
        ⟨fun p ↦ (p.1, ⟨p.2, trivial⟩), continuous_fst.prodMk (continuous_snd.subtype_mk _)⟩
      map_zero_left := fun x ↦ F.apply_zero ⟨x, trivial⟩
      map_one_left := fun x ↦ F.apply_one ⟨x, trivial⟩ }, fun _ _ ↦ rfl⟩

omit [TopologicalSpace X] in
/-- The free mapping cylinder contains the whole bottom `X × {0}`.
Catches the top `X × {1}` in place of the bottom.
Catalogue: ht-con-mapping-cylinder-2. -/
theorem mk_zero_mem_freeMappingCylinder (A : Set X) (x : X) :
    (x, (0 : I)) ∈ A.freeMappingCylinder :=
  Or.inl ⟨trivial, rfl⟩

omit [TopologicalSpace X] in
/-- The top `X × {1}` meets the free mapping cylinder exactly in `A × {1}`.
Catches a cylinder containing all of `X × I`, or the top `X × {1}` in place of the bottom.
Catalogue: ht-con-mapping-cylinder-2. -/
theorem mk_one_mem_freeMappingCylinder_iff (A : Set X) (x : X) :
    (x, (1 : I)) ∈ A.freeMappingCylinder ↔ x ∈ A := by
  constructor
  · rintro (h | h)
    · exact absurd h.2 one_ne_zero
    · exact h.1
  · exact fun h ↦ Or.inr ⟨h, trivial⟩

/-- Characterisation (Hatcher's retraction argument): if `(X, A)` has the homotopy extension
property then `Mi = X × {0} ∪ A × I` is a retract of `X × I`.
Catches a homotopy extension property without the extension condition on `A`, and a cylinder
with the wrong end.
Catalogue: ht-con-mapping-cylinder-2. -/
theorem isRetract_freeMappingCylinder {A : Set X} (h : A.HasHomotopyExtensionProperty) :
    A.freeMappingCylinder.IsRetract := by
  have hmA : ∀ (a : A) (t : I), ((a : X), t) ∈ A.freeMappingCylinder :=
    fun a _ ↦ Or.inr ⟨a.2, trivial⟩
  obtain ⟨g₁, G, hG⟩ := h A.freeMappingCylinder
    ⟨fun x ↦ ⟨(x, 0), mk_zero_mem_freeMappingCylinder A x⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
    ⟨fun a ↦ ⟨(a, 1), hmA a 1⟩, (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
    { toContinuousMap := ⟨fun p ↦ ⟨(p.2, p.1), hmA p.2 p.1⟩,
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).subtype_mk _⟩
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  refine ⟨G.toContinuousMap.comp ContinuousMap.prodSwap, ?_⟩
  rintro ⟨⟨x, t⟩, hx | hx⟩
  · obtain rfl : t = 0 := hx.2
    exact G.apply_zero x
  · exact hG t ⟨x, hx.1⟩

/-- Characterisation: in a Hausdorff space, if the free mapping cylinder of `A` is a retract of
`X × I` then `A` is closed (it is where the retraction fixes the top `X × {1}`).
Catalogue: ht-con-mapping-cylinder-2. -/
theorem isClosed_of_isRetract_freeMappingCylinder [T2Space X] {A : Set X}
    (h : A.freeMappingCylinder.IsRetract) : IsClosed A := by
  obtain ⟨r, hr⟩ := h
  have hA : A = {x | (r (x, 1) : X × I) = (x, 1)} := by
    ext x
    constructor
    · intro hx
      exact congrArg Subtype.val (hr ⟨(x, 1), Or.inr ⟨hx, trivial⟩⟩)
    · intro hx
      have hx' : (r (x, 1) : X × I) = (x, 1) := hx
      have hmem : (x, (1 : I)) ∈ A.freeMappingCylinder := hx' ▸ (r (x, 1)).2
      exact (mk_one_mem_freeMappingCylinder_iff A x).1 hmem
  rw [hA]
  exact isClosed_eq
    (continuous_subtype_val.comp (r.continuous.comp (continuous_id.prodMk continuous_const)))
    (continuous_id.prodMk continuous_const)

/-- Non-instance: `(ℝ, (0, ∞))` does not have the homotopy extension property, since `(0, ∞)` is
not closed. Catches a homotopy extension property that does not constrain the extension on `A`
(then every pair has it).
Catalogue: ht-def-homotopy-extension-property. -/
theorem not_hasHomotopyExtensionProperty_Ioi :
    ¬ (Set.Ioi (0 : ℝ)).HasHomotopyExtensionProperty := fun h ↦ by
  have hc := isClosed_of_isRetract_freeMappingCylinder (isRetract_freeMappingCylinder h)
  have h0 : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    rw [← hc.closure_eq, closure_Ioi]
    exact Set.mem_Ici.2 le_rfl
  exact (lt_irrefl (0 : ℝ)) (Set.mem_Ioi.1 h0)

/-- The straight-line homotopy `h(x, t) = (1 - t) x` on `ℝ`. -/
def straightLine : C(ℝ × I, ℝ) :=
  ⟨fun p ↦ (1 - (p.2 : ℝ)) * p.1,
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul continuous_fst⟩

/-- The straight-line homotopy `h(x, t) = (1 - t) x` on the convex set `ℝ`, from the
identity to the constant map at `0`, is a deformation. Catches `h₁ = 1` in place of `h₀ = 1`.
Catalogue: ht-def-deformation. -/
theorem isDeformation_straightLine : straightLine.IsDeformation := fun x ↦ by
  simp [straightLine]

/-- Non-instance: the constant homotopy at `0` on `ℝ` is not a deformation.
Catches a vacuous condition.
Catalogue: ht-def-deformation. -/
theorem not_isDeformation_const : ¬ (ContinuousMap.const (ℝ × I) (0 : ℝ)).IsDeformation :=
  fun h ↦ by
    have h1 := h 1
    norm_num at h1

/-- Agreement: a Mathlib homotopy from `1_X`, in the field's cylinder form, is a deformation.
Catches a deformation required to end at the identity.
Catalogue: ht-def-deformation. -/
theorem isDeformation_onCylinder {f : C(X, X)} (F : (ContinuousMap.id X).Homotopy f) :
    F.onCylinder.IsDeformation :=
  fun x ↦ F.apply_zero x

section RelY

variable {Y W Z : Type} [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Z]

/-- `W ≃ W rel Y`, with `φ = ψ = 1`.
Catalogue: ht-def-homotopy-equivalence-rel-y. -/
theorem nonempty_homotopyEquivRel_refl (iW : C(Y, W)) :
    Nonempty (ContinuousMap.HomotopyEquivRel iW iW) :=
  ⟨{ toFun := .id W
     invFun := .id W
     toFun_comp := ContinuousMap.id_comp iW
     invFun_comp := ContinuousMap.id_comp iW
     left_inv := .refl _
     right_inv := .refl _ }⟩

/-- For `Y = ∅`, `W ≃ Z rel Y` reduces to ordinary homotopy equivalence `W ≃ Z`.
Catalogue: ht-def-homotopy-equivalence-rel-y. -/
theorem nonempty_homotopyEquivRel_iff_of_isEmpty [IsEmpty Y] (iW : C(Y, W)) (iZ : C(Y, Z)) :
    Nonempty (ContinuousMap.HomotopyEquivRel iW iZ) ↔
      Nonempty (ContinuousMap.HomotopyEquiv W Z) := by
  have hW : Set.range iW = ∅ := Set.range_eq_empty _
  have hZ : Set.range iZ = ∅ := Set.range_eq_empty _
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.toFun, e.invFun, by simpa [hW] using e.left_inv, by simpa [hZ] using e.right_inv⟩⟩
  · rintro ⟨e⟩
    exact ⟨{ toFun := e.toFun
             invFun := e.invFun
             toFun_comp := ContinuousMap.ext fun y ↦ isEmptyElim y
             invFun_comp := ContinuousMap.ext fun y ↦ isEmptyElim y
             left_inv := by simpa [hW] using e.left_inv
             right_inv := by simpa [hZ] using e.right_inv }⟩

/-- Characterisation, easiest instance: a homotopy equivalence `W ≃ W rel W` is the identity,
since `φ` restricts to the identity on `Y = W`. This separates the notion from a homotopy
equivalence of pairs, which would allow for instance `φ = not` on `Bool`.
Catalogue: ht-def-homotopy-equivalence-rel-y. -/
theorem homotopyEquivRel_self_toFun
    (e : ContinuousMap.HomotopyEquivRel (ContinuousMap.id W) (ContinuousMap.id W)) :
    e.toFun = ContinuousMap.id W := by
  simpa using e.toFun_comp

end RelY

/-- The `x`-axis `y ↦ (y, 0)` of the plane `ℝ²`. -/
def xAxis : C(ℝ, ℝ × ℝ) :=
  ⟨fun y ↦ (y, 0), continuous_id.prodMk continuous_const⟩

/-- The standard example: the plane deformation retracts onto the `x`-axis rel the axis, so
`ℝ² ≃ ℝ rel ℝ` with `φ(x, y) = x`, `ψ(x) = (x, 0)` and the vertical homotopy `(x, y) ↦ (x, t y)`
from `ψφ` to `1`, fixed on the axis (Hatcher, §0, p. 16).
Catalogue: ht-def-homotopy-equivalence-rel-y. -/
def planeEquivRelXAxis : ContinuousMap.HomotopyEquivRel xAxis (ContinuousMap.id ℝ) where
  toFun := ContinuousMap.fst
  invFun := xAxis
  toFun_comp := rfl
  invFun_comp := rfl
  left_inv := ⟨{
    toFun := fun p ↦ (p.2.1, (p.1 : ℝ) * p.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ ↦ by simp [xAxis]
    map_one_left := fun _ ↦ by simp
    prop' := by
      rintro t _ ⟨y, rfl⟩
      simp [xAxis] }⟩
  right_inv := .refl _

/-- A contractible subspace is contractible in any space containing it.
Catalogue: ht-def-a-is-contractible-in-x. -/
theorem isContractibleIn_of_contractibleSpace {A : Set X} [ContractibleSpace A] :
    A.IsContractibleIn := by
  have h := (id_nullhomotopic A).comp_right ((ContinuousMap.id X).restrict A)
  rwa [ContinuousMap.comp_id] at h

/-- Sanity check: the two-point subspace `{0, 1}` is contractible in `ℝ` but is not contractible
itself. This separates "`A` is contractible" from "`A` is contractible in `X`".
Catalogue: ht-def-a-is-contractible-in-x. -/
theorem isContractibleIn_zero_one :
    ({0, 1} : Set ℝ).IsContractibleIn ∧ ¬ ContractibleSpace ({0, 1} : Set ℝ) := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · have h := (id_nullhomotopic ℝ).comp_left ((ContinuousMap.id ℝ).restrict ({0, 1} : Set ℝ))
    rwa [ContinuousMap.id_comp] at h
  · have hc : IsPreconnected ({0, 1} : Set ℝ) :=
      isPreconnected_iff_preconnectedSpace.mpr inferInstance
    have h := hc.Icc_subset (a := 0) (b := 1) (by simp) (by simp)
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num [Set.mem_Icc])
    norm_num at h

/-- Degenerate case: `∅` is contractible in `X` iff `X` is nonempty (the inclusion must be
homotopic to a constant map into `X`). Catches a definition making `∅` contractible in `∅`.
Catalogue: ht-def-a-is-contractible-in-x. -/
theorem isContractibleIn_empty_iff : (∅ : Set X).IsContractibleIn ↔ Nonempty X := by
  constructor
  · rintro ⟨x, -⟩
    exact ⟨x⟩
  · rintro ⟨x⟩
    refine ⟨x, ?_⟩
    rw [show (ContinuousMap.id X).restrict (∅ : Set X) = ContinuousMap.const _ x from
      ContinuousMap.ext fun a ↦ a.2.elim]

/-- The set of points of `X ∖ A` that a point of `X ⊔ {∗}` is, constant on the classes
of `X/A`. -/
def cofiberCode (A : Set X) : A.Cofiber → Set X :=
  Quot.lift (Sum.elim (fun x ↦ {y | y = x ∧ x ∉ A}) fun _ ↦ ∅) <| by
    rintro _ _ ⟨a, ha, rfl, rfl⟩
    ext y
    simp [ha]

/-- `A` is collapsed to the basepoint of `X/A`.
Catches a quotient collapsing the complement of `A`.
Catalogue: ht-def-cofiber. -/
theorem cofiber_proj_of_mem (A : Set X) {a : X} (ha : a ∈ A) :
    Set.Cofiber.proj A a = Set.Cofiber.pt A :=
  Quot.sound ⟨a, ha, rfl, rfl⟩

/-- Nothing outside `A` is identified: `X → X/A` is injective on `X ∖ A`.
Catches a quotient identifying more than `A`.
Catalogue: ht-def-cofiber. -/
theorem cofiber_proj_injOn (A : Set X) : Set.InjOn (Set.Cofiber.proj A) Aᶜ := by
  intro x hx y _ hxy
  have hmem : x ∈ cofiberCode A (Set.Cofiber.proj A x) := ⟨rfl, hx⟩
  rw [hxy] at hmem
  exact (show x = y ∧ y ∉ A from hmem).1

/-- Degenerate case (Hatcher's convention `X/∅ = X₊`): the basepoint of `X/∅` is a new point,
not in the image of `X`. Catches `X/∅ = X` with a basepoint chosen in `X`.
Catalogue: ht-def-cofiber. -/
theorem cofiber_empty_proj_ne_pt (x : X) : Set.Cofiber.proj ∅ x ≠ Set.Cofiber.pt ∅ := by
  intro h
  have hmem : x ∈ cofiberCode ∅ (Set.Cofiber.proj ∅ x) := ⟨rfl, fun h ↦ h⟩
  rw [h] at hmem
  exact (show False from hmem)

omit [TopologicalSpace X] in
/-- Degenerate case: `X/X` is a point. Catches a quotient that does not collapse `A`.
Catalogue: ht-def-cofiber. -/
theorem subsingleton_cofiber_univ : Subsingleton (Set.univ : Set X).Cofiber := by
  have key : ∀ c : (Set.univ : Set X).Cofiber, c = Set.Cofiber.pt _ := by
    rintro ⟨x | ⟨⟩⟩
    · exact Quot.sound ⟨x, trivial, rfl, rfl⟩
    · rfl
  exact ⟨fun a b ↦ (key a).trans (key b).symm⟩

end HomotopyExtension.Sanity
