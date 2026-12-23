/-
Tests for the flat principal bundle of a homomorphism from the fundamental group.
-/
import Canon.FiniteGauge.Holonomy.Sanity
import Canon.Published2.FiniteGauge.FlatBundle

/-!
# Tests for `Published2.FiniteGauge.flatBundle`

* The points of the bundle, its projection, the action of the group and parallel transport.
* The holonomy of the bundle is the inverse of the given homomorphism; two bundles are isomorphic
  exactly when the homomorphisms are conjugate; every principal bundle of a discrete group arises.
* The bundle is trivial exactly when the homomorphism is, and connected exactly when the
  homomorphism is onto.  The bundle of the identity is the universal cover.
* The connected double cover of the circle.
-/

namespace Published2.FiniteGauge.FlatBundleTest

open CategoryTheory MulOpposite Topology
open _root_.FiniteGauge

universe u v

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] {x₀ : X} {G : Type v} [Group G]

/-- The point `[z, h]` of the flat bundle given by a class `z` of paths from `x₀` and `h` in `G`. -/
def pt (ρ : FundamentalGroup.Concat X x₀ →* G) (z : UniversalCover X x₀) (h : G) :
    (flatBundle ρ).TotalSpace :=
  Quot.mk _ (z, h)

/-- Every point of the flat bundle is of the form `[z, h]`. -/
theorem exists_pt_eq (ρ : FundamentalGroup.Concat X x₀ →* G) (e : (flatBundle ρ).TotalSpace) :
    ∃ z h, pt ρ z h = e := by
  obtain ⟨⟨z, h⟩⟩ := e
  exact ⟨z, h, rfl⟩

/-- The point `[z, h]` lies over the end point of the paths of the class `z`. -/
theorem proj_pt (ρ : FundamentalGroup.Concat X x₀ →* G) (z : UniversalCover X x₀) (h : G) :
    (flatBundle ρ).proj (pt ρ z h) = z.proj :=
  rfl

/-- The group acts from the right, by `[z, h] · g = [z, h g]`. -/
theorem op_smul_pt (ρ : FundamentalGroup.Concat X x₀ →* G) (z : UniversalCover X x₀) (g h : G) :
    op g • pt ρ z h = pt ρ z (h * g) :=
  rfl

/-- Two pairs give the same point exactly when a loop `c` at `x₀` carries one to the other: it is
run through before the path and multiplies the group element by `ρ c` from the left. -/
theorem pt_eq_pt_iff (ρ : FundamentalGroup.Concat X x₀ →* G) (z z' : UniversalCover X x₀)
    (h h' : G) :
    pt ρ z h = pt ρ z' h' ↔ ∃ c, z' = UniversalCover.loopTrans c z ∧ h' = ρ c * h := by
  let _ : MulAction (FundamentalGroup.Concat X x₀) G := MulAction.compHom G ρ
  refine (ActionCover.mk_eq_mk_iff (z, h) (z', h')).trans (exists_congr fun c => ?_)
  exact Prod.ext_iff

/-- The point `[x₀, 1]` of the fibre over the base point, with `x₀` the constant path. -/
def base (ρ : FundamentalGroup.Concat X x₀ →* G) : (flatBundle ρ).proj ⁻¹' {x₀} :=
  ⟨pt ρ (UniversalCover.basepoint x₀) 1, rfl⟩

/-- Parallel transport: the lift of a path `γ` from `x` to `y` that starts at `[z, h]` ends at the
point `[z γ, h]`. -/
theorem monodromy_pt (ρ : FundamentalGroup.Concat X x₀ →* G) {x y : X}
    (c : Path.Homotopic.Quotient x₀ x) (γ : Path.Homotopic.Quotient x y) (h : G) :
    ((flatBundle ρ).isQuotientCoveringMap.isCoveringMap.monodromy γ ⟨pt ρ ⟨x, c⟩ h, rfl⟩ :
        (flatBundle ρ).TotalSpace) = pt ρ ⟨y, c.trans γ⟩ h := by
  let _ : MulAction (FundamentalGroup.Concat X x₀) G := MulAction.compHom G ρ
  exact _root_.ActionCover.monodromy_proj
    SemilocallySimplyConnectedSpace.semilocallySimplyConnected c γ h

/-- The holonomy of the flat bundle is the given homomorphism: the lift of a loop `c` that starts
at `[x₀, 1]` ends at the translate of this point by the inverse of `ρ c`. -/
theorem holonomy_base (ρ : FundamentalGroup.Concat X x₀ →* G) (c : FundamentalGroup X x₀) :
    (flatBundle ρ).holonomy (base ρ) c = (ρ (op c))⁻¹ := by
  have h1 := (flatBundle ρ).op_holonomy_smul (base ρ) c
  have h2 : ((flatBundle ρ).isQuotientCoveringMap.isCoveringMap.monodromy c (base ρ) :
      (flatBundle ρ).TotalSpace) = op (ρ (op c))⁻¹ • (base ρ : (flatBundle ρ).TotalSpace) := by
    refine (monodromy_pt ρ (Path.Homotopic.Quotient.refl x₀) c 1).trans ?_
    refine ((pt_eq_pt_iff ρ _ _ _ _).mpr ⟨op c, ?_, ?_⟩).symm
    · change (⟨x₀, (Path.Homotopic.Quotient.refl x₀).trans c⟩ : UniversalCover X x₀) =
        ⟨x₀, (FundamentalGroup.toPath c).trans (Path.Homotopic.Quotient.refl x₀)⟩
      rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
    · change (1 : G) = ρ (op c) * (1 * (ρ (op c))⁻¹)
      group
  have := (flatBundle ρ).isQuotientCoveringMap.isCancelSMul
  exact op_injective (IsCancelSMul.right_cancel _ _ _ (h1.trans h2))

/-- Two flat bundles are isomorphic exactly when their homomorphisms are conjugate. -/
theorem isIsomorphic_flatBundle_iff (ρ ρ' : FundamentalGroup.Concat X x₀ →* G) :
    IsIsomorphic (flatBundle ρ) (flatBundle ρ') ↔ ∃ g : G, ∀ c, ρ' c = g * ρ c * g⁻¹ := by
  rw [PrincipalBundleB.isIsomorphic_iff_conj _ _ (base ρ) (base ρ')]
  refine exists_congr fun g => ⟨fun h c => ?_, fun h c => ?_⟩
  · have h1 := h c.unop
    rw [holonomy_base, holonomy_base, op_unop] at h1
    rw [← inv_inj, h1]
    group
  · rw [holonomy_base, holonomy_base, h]
    group

/-- Every principal bundle for a discrete group is a flat bundle: that of the homomorphism which
sends a loop to the inverse of its holonomy at a point of the fibre. -/
theorem isIsomorphic_flatBundle (P : PrincipalBundleB G X) (e : P.proj ⁻¹' {x₀})
    (ρ : FundamentalGroup.Concat X x₀ →* G) (h : ∀ c, ρ c = (P.holonomy e c.unop)⁻¹) :
    IsIsomorphic P (flatBundle ρ) := by
  rw [PrincipalBundleB.isIsomorphic_iff_conj _ _ e (base ρ)]
  refine ⟨1, fun c => ?_⟩
  rw [holonomy_base, h, inv_inv, one_mul, inv_one, mul_one, unop_op]

/-- The flat bundle is trivial exactly when the homomorphism is. -/
theorem nonempty_iso_trivial_iff (ρ : FundamentalGroup.Concat X x₀ →* G) :
    Nonempty (flatBundle ρ ≅ PrincipalBundleB.trivial G X) ↔ ρ = 1 := by
  have e : (PrincipalBundleB.trivial G X).proj ⁻¹' {x₀} := ⟨((x₀, 1) : X × G), rfl⟩
  refine (PrincipalBundleB.isIsomorphic_iff_conj _ _ (base ρ) e).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    ext c
    have h := hg c.unop
    rw [PrincipalBundleB.holonomy_trivial, holonomy_base, op_unop, MonoidHom.one_apply] at h
    have h2 := congrArg (fun a => g⁻¹ * a * g) h
    simpa [mul_assoc] using h2.symm
  · rintro rfl
    refine ⟨1, fun c => ?_⟩
    rw [PrincipalBundleB.holonomy_trivial, holonomy_base]
    simp

/-- The total space of the flat bundle is path connected exactly when the homomorphism is onto. -/
theorem pathConnectedSpace_totalSpace_iff (ρ : FundamentalGroup.Concat X x₀ →* G) :
    PathConnectedSpace (flatBundle ρ).TotalSpace ↔ Function.Surjective ρ := by
  constructor
  · intro _ g
    obtain ⟨c, hc⟩ := (flatBundle ρ).holonomy_surjective_of_pathConnectedSpace (base ρ) g⁻¹
    rw [holonomy_base] at hc
    exact ⟨op c, inv_injective hc⟩
  · intro hρ
    let _ : MulAction (FundamentalGroup.Concat X x₀) G := MulAction.compHom G ρ
    have := UniversalCover.simplyConnectedSpace (x₀ := x₀)
      SemilocallySimplyConnectedSpace.semilocallySimplyConnected
    have hc : Continuous fun z => pt ρ z 1 := _root_.ActionCover.continuous_mk (1 : G)
    refine Function.Surjective.pathConnectedSpace (f := fun z => pt ρ z 1) (fun e => ?_) hc
    obtain ⟨z, h, rfl⟩ := exists_pt_eq ρ e
    obtain ⟨c, rfl⟩ := hρ h
    let _ := UniversalCover.mulAction x₀
    exact ⟨c⁻¹ • z, (pt_eq_pt_iff ρ _ _ _ _).mpr ⟨c, (smul_inv_smul c z).symm, (mul_one _).symm⟩⟩

/-- The flat bundle of the identity of the fundamental group is the universal cover: sending a class
`z` of paths to `[z, 1]` is a homeomorphism. -/
theorem isHomeomorph_pt_id (x₀ : X) :
    IsHomeomorph fun z : UniversalCover X x₀ =>
      pt (MonoidHom.id (FundamentalGroup.Concat X x₀)) z 1 := by
  let _ := UniversalCover.mulAction x₀
  have hU := UniversalCover.isQuotientCoveringMap_proj (x₀ := x₀)
    SemilocallySimplyConnectedSpace.semilocallySimplyConnected
  let _ : MulAction (FundamentalGroup.Concat X x₀) (FundamentalGroup.Concat X x₀) :=
    MulAction.compHom _ (MonoidHom.id (FundamentalGroup.Concat X x₀))
  have hc : Continuous fun z : UniversalCover X x₀ =>
      pt (MonoidHom.id (FundamentalGroup.Concat X x₀)) z 1 :=
    _root_.ActionCover.continuous_mk (1 : FundamentalGroup.Concat X x₀)
  have hloc : IsLocalHomeomorph fun z : UniversalCover X x₀ =>
      pt (MonoidHom.id (FundamentalGroup.Concat X x₀)) z 1 :=
    IsLocalHomeomorph.of_comp (g := (flatBundle (MonoidHom.id _)).proj)
      hU.isCoveringMap.isLocalHomeomorph
      (flatBundle _).isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph hc
  refine ⟨hc, hloc.isOpenMap, fun z z' h => ?_, fun e => ?_⟩
  · obtain ⟨c, rfl, h1⟩ := (pt_eq_pt_iff _ _ _ _ _).mp h
    have h2 : c = 1 := (h1.trans (mul_one c)).symm
    rw [h2]
    exact (one_smul (FundamentalGroup.Concat X x₀) z).symm
  · obtain ⟨z, c, rfl⟩ := exists_pt_eq _ e
    exact ⟨c⁻¹ • z, (pt_eq_pt_iff _ _ _ _ _).mpr ⟨c, (smul_inv_smul c z).symm, (mul_one c).symm⟩⟩

section Circle

local instance : SemilocallySimplyConnectedSpace Circle :=
  Circle.semilocallySimplyConnectedSpace

local instance : LocallyPathConnectedSpace Circle :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle

/-- The homomorphism from the fundamental group of the circle to `{1, -1}` that counts the turns of
a loop modulo two. -/
noncomputable def parity : FundamentalGroup.Concat Circle 1 →* ℤˣ :=
  (zpowersHom ℤˣ (-1)).comp ((Circle.fundamentalGroupEquiv 1).toMonoidHom.comp
    (MulEquiv.inv' (FundamentalGroup Circle 1)).symm.toMonoidHom)

/-- A loop that turns `k` times around the circle has the value `(-1) ^ k`. -/
theorem parity_op (c : FundamentalGroup Circle 1) :
    parity (op c) = (-1) ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 c) := by
  change (-1 : ℤˣ) ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 c⁻¹) = _
  rw [map_inv, toAdd_inv, zpow_neg, Int.units_inv_eq_self]

/-- An example: the flat bundle of the parity of the winding number over the circle is connected and
not trivial.  It is the connected double cover of the circle. -/
theorem pathConnectedSpace_parity_and_not_trivial :
    PathConnectedSpace (flatBundle parity).TotalSpace ∧
      ¬ Nonempty (flatBundle parity ≅ PrincipalBundleB.trivial ℤˣ Circle) := by
  have h : ∃ c, parity c = -1 := by
    obtain ⟨c, hc⟩ := (Circle.fundamentalGroupEquiv 1).surjective (Multiplicative.ofAdd 1)
    exact ⟨op c, by rw [parity_op, hc]; rfl⟩
  refine ⟨(pathConnectedSpace_totalSpace_iff parity).mpr fun u => ?_, ?_⟩
  · rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact h
  · rw [nonempty_iso_trivial_iff]
    intro h1
    obtain ⟨c, hc⟩ := h
    rw [h1, MonoidHom.one_apply] at hc
    exact absurd hc (by decide)

end Circle

end Published2.FiniteGauge.FlatBundleTest
