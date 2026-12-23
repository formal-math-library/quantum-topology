/-
Tests of the extension of the structure group.
-/
import Canon.Published3.Topology.StructureGroupExtension
import Canon.Topology.FiberBundle.Associated
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Constructions

/-!
# Tests of the extension of the structure group

* Two pairs are in one class exactly when they differ by one element of `G`.  Over a point the space
  is `K/χ(G)`, for the translations of `G` it is `K`.
* The equivariant maps from `X` to a space `Y` with an action of `K` are the equivariant maps from
  `(X × K)/G`.
* The orbits of `K` are those of `G` on `X`, and `K` acts freely if `G` does.
* For a principal bundle it is the library's extension of the structure group.
-/

namespace Published3.StructureGroupExtensionSanity

open StructureGroupExtension

variable {G K : Type*} [Group G] [Group K] (χ : G →* K) {X Y : Type*} [MulAction G X]

/-! ### Classes -/

/-- Moving an element of `G` from the first entry to the second. -/
theorem mk_smul (g : G) (x : X) (k : K) : mk χ (g • x) k = mk χ x (k * χ g) :=
  Quot.sound ⟨g, rfl, rfl⟩

/-- The group `K` acts on the second entry. -/
theorem smul_mk (k l : K) (x : X) : k • mk χ x l = mk χ x (k * l) :=
  rfl

/-- The pairs in one class are those that differ by one element of `G`. -/
theorem mk_eq_mk_iff (x y : X) (k l : K) :
    mk χ x k = mk χ y l ↔ ∃ g : G, x = g • y ∧ l = k * χ g := by
  have he : Equivalence fun p q : X × K => ∃ g : G, p.1 = g • q.1 ∧ q.2 = p.2 * χ g :=
    ⟨fun p => ⟨1, by simp⟩, fun ⟨g, h1, h2⟩ => ⟨g⁻¹, by simp [h1], by simp [h2]⟩,
      fun ⟨g, h1, h2⟩ ⟨g', h3, h4⟩ =>
        ⟨g * g', by rw [h1, h3, mul_smul], by rw [h4, h2, map_mul, mul_assoc]⟩⟩
  exact ⟨fun h => he.eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun ⟨g, hx, hl⟩ => by rw [hx, hl, mk_smul]⟩

/-- Over a point the classes are the cosets of the image of `G`. -/
theorem mk_point_eq_iff [Subsingleton X] (x : X) (k l : K) :
    mk χ x k = mk χ x l ↔ k⁻¹ * l ∈ χ.range := by
  rw [mk_eq_mk_iff]
  exact exists_congr fun g => ⟨fun h => by rw [h.2, inv_mul_cancel_left],
    fun h => ⟨Subsingleton.elim _ _, by rw [h, mul_inv_cancel_left]⟩⟩

/-- For the group with three elements acting on itself, `(g, 1)` is in the class of `(1, g)`. -/
theorem mk_zmod :
    mk (MonoidHom.id (Multiplicative (ZMod 3))) (Multiplicative.ofAdd (1 : ZMod 3)) 1 =
      mk _ (Multiplicative.ofAdd (0 : ZMod 3)) (Multiplicative.ofAdd 1) :=
  (mk_eq_mk_iff _ _ _ _ _).2 ⟨Multiplicative.ofAdd 1, by decide, by decide⟩

/-! ### The action of `K` -/

/-- Two classes lie in one orbit of `K` exactly when their points lie in one orbit of `G`. -/
theorem mk_mem_orbit_iff (x y : X) (k l : K) :
    mk χ x k ∈ MulAction.orbit K (mk χ y l) ↔ x ∈ MulAction.orbit G y := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨g, hg, -⟩ := (mk_eq_mk_iff χ _ _ _ _).1 (ha.symm.trans (smul_mk χ a l y))
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨k * χ g * l⁻¹, (smul_mk χ _ _ _).trans (by rw [inv_mul_cancel_right, ← mk_smul])⟩

/-- If `G` acts freely on `X`, then `K` acts freely. -/
theorem eq_one_of_smul_eq (h : ∀ (g : G) (x : X), g • x = x → g = 1) (k : K)
    (z : StructureGroupExtension χ X) (hz : k • z = z) : k = 1 := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨g, hg, hk⟩ := (mk_eq_mk_iff χ p.1 p.1 _ p.2).1 hz
    rw [h g p.1 hg.symm, map_one, mul_one, eq_comm, mul_eq_right] at hk
    exact hk

/-! ### Topology -/

/-- The equivariant maps from `X` to a space with an action of `K` extend to the quotient, in one
way. -/
theorem existsUnique_equivariant [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
    [MulAction K Y] [ContinuousSMul K Y] (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = χ g • f x) :
    ∃! F : C(StructureGroupExtension χ X, Y), (∀ (k : K) z, F (k • z) = k • F z) ∧
      ∀ x, F (mk χ x 1) = f x := by
  refine ⟨⟨Quot.lift (fun p => p.2 • f p.1) fun p q ⟨g, h1, h2⟩ => ?_,
    continuous_quot_lift _ (continuous_snd.smul (f.continuous.comp continuous_fst))⟩,
    ⟨fun k => Quot.ind fun p => ?_, fun x => one_smul K (f x)⟩, fun F ⟨h1, h2⟩ => ?_⟩
  · rw [h1, h2, hf, smul_smul]
  · exact mul_smul k p.2 (f p.1)
  · refine ContinuousMap.ext (Quot.ind fun p => ?_)
    have h3 := h1 p.2 (mk χ p.1 1)
    rw [smul_mk, mul_one, h2] at h3
    exact h3

/-- For the translations of `G` the space is `K`. -/
theorem exists_homeomorph_translation [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul K]
    (hχ : Continuous χ) :
    ∃ e : StructureGroupExtension χ G ≃ₜ K, ∀ g k, e (mk χ g k) = k * χ g :=
  ⟨{  toFun := Quot.lift (fun p => p.2 * χ p.1) fun p q ⟨g, h1, h2⟩ => by
        rw [h1, h2, smul_eq_mul, map_mul, mul_assoc]
      invFun := mk χ 1
      left_inv := Quot.ind fun p => (mk_eq_mk_iff χ _ _ _ _).2 ⟨p.1⁻¹, by simp, by simp⟩
      right_inv := fun k => (congrArg (k * ·) (map_one χ)).trans (mul_one k)
      continuous_toFun := continuous_quot_lift _ (continuous_snd.mul (hχ.comp continuous_fst))
      continuous_invFun := continuous_quot_mk.comp (Continuous.prodMk_right 1) }, fun _ _ => rfl⟩

/-- For the trivial group acting on a point, the space is `K`; for the units of the integers it is
discrete. -/
theorem isOpen_mk_units : IsOpen {mk (1 : Unit →* ℤˣ) () 1} :=
  isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_discrete _)

/-- For a principal `G`-bundle `P`, on whose total space `g` acts from the left as `g⁻¹` does from
the right, it is the library's extension of the structure group of `P`. -/
theorem exists_homeomorph_extendGroup {B : Type*} [TopologicalSpace B] [TopologicalSpace G]
    [TopologicalSpace K] [IsTopologicalGroup K] (ρ : G →ₜ* K) (P : PrincipalBundle G B) :
    letI := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
    ∃ e : StructureGroupExtension (ρ : G →* K) P.E ≃ₜ P.extendGroup ρ,
      ∀ p k, e (mk _ p k) = PrincipalBundle.extendGroup.mk ρ (p, k⁻¹) := by
  let _ := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
  have hsmul : ∀ (g : G) (p : P.E), g • p = MulOpposite.op g⁻¹ • p := fun _ _ => rfl
  exact ⟨{
    toFun := Quot.map (fun p => (p.1, p.2⁻¹)) fun p q ⟨g, h1, h2⟩ => ⟨g⁻¹, by
      rw [h1, h2, hsmul]
      simp⟩
    invFun := Quot.map (fun p => (p.1, p.2⁻¹)) fun p q ⟨g, h⟩ => ⟨g⁻¹, by
      rw [h, hsmul]
      simp, by
      rw [h]
      simp⟩
    left_inv := Quot.ind fun p => congrArg (mk _ p.1) (inv_inv p.2)
    right_inv := Quot.ind fun p =>
      congrArg (fun k => PrincipalBundle.extendGroup.mk ρ (p.1, k)) (inv_inv p.2)
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk continuous_snd.inv))
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk continuous_snd.inv)) }, fun _ _ => rfl⟩

end Published3.StructureGroupExtensionSanity
