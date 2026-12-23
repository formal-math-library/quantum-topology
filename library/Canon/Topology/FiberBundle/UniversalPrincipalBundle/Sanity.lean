import Canon.Topology.FiberBundle.UniversalPrincipalBundle
import Canon.Lemmas.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

section

open Bundle MulOpposite

universe u

namespace UniversalPrincipalBundle

/-- The group `ℝ`, written multiplicatively, is contractible. -/
instance : ContractibleSpace (Multiplicative ℝ) := inferInstanceAs (ContractibleSpace ℝ)

/-- Two points of `G × G` lie in the same orbit of the diagonal left action iff they have the same
⸢difference⸣ `a⁻¹ * b`. -/
theorem orbitRel_prod_iff {H : Type*} [Group H] (p q : H × H) :
    MulAction.orbitRel H (H × H) p q ↔ p.1⁻¹ * p.2 = q.1⁻¹ * q.2 := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    simp [mul_assoc]
  · intro h
    exact ⟨p.1 * q.1⁻¹, Prod.ext (by simp) (by simp [mul_assoc, ← h])⟩

/-- The orbit space of the diagonal action is `ℝ`, by `[(a, b)] ↦ a⁻¹ * b`. -/
noncomputable def diagBaseHomeomorph :
    Quotient (MulAction.orbitRel (Multiplicative ℝ) (Multiplicative ℝ × Multiplicative ℝ)) ≃ₜ
      Multiplicative ℝ where
  toFun := Quotient.lift (fun p : Multiplicative ℝ × Multiplicative ℝ ↦ p.1⁻¹ * p.2)
    fun a b h ↦ (orbitRel_prod_iff a b).1 h
  invFun g := Quotient.mk _ (1, g)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h p => exact Quotient.sound ((orbitRel_prod_iff _ _).2 (by rw [inv_one, one_mul]; rfl))
  right_inv g := by
    change (1 : Multiplicative ℝ)⁻¹ * g = g
    simp
  continuous_toFun := Continuous.quotient_lift (by fun_prop) _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

/-- The orbit space of the diagonal action is Hausdorff. -/
instance diag_t2Space : T2Space
    (Quotient (MulAction.orbitRel (Multiplicative ℝ) (Multiplicative ℝ × Multiplicative ℝ))) :=
  haveI : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  diagBaseHomeomorph.symm.t2Space

/-- The orbit space of the diagonal action is paracompact. -/
instance diag_paracompactSpace : ParacompactSpace
    (Quotient (MulAction.orbitRel (Multiplicative ℝ) (Multiplicative ℝ × Multiplicative ℝ))) :=
  haveI : ParacompactSpace (Multiplicative ℝ) := inferInstanceAs (ParacompactSpace ℝ)
  diagBaseHomeomorph.isClosedEmbedding.paracompactSpace

/-- The universal bundle `ℝ → ℝ × ℝ → ℝ` of the (contractible) group `ℝ`, acting diagonally by
translation; the section `b ↦ (1, b)` is global and the translation function is `y₁ * x₁⁻¹`.
It shows that the conditions can be met by a free action whose base is not a point. -/
noncomputable def diagBundle : UniversalPrincipalBundle (Multiplicative ℝ) where
  E := Multiplicative ℝ × Multiplicative ℝ
  free g x h := by simpa using congrArg Prod.fst h
  isNumerable := IsNumerable.of_paracompactSpace (fun g x h ↦ by simpa using congrArg Prod.fst h)
    (fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, fun y ↦ (1, diagBaseHomeomorph y.1),
      continuous_const.prodMk (diagBaseHomeomorph.continuous.comp continuous_subtype_val),
      fun ⟨y, _⟩ ↦ diagBaseHomeomorph.symm_apply_apply y⟩)
    ⟨fun p ↦ p.1.2.1 * p.1.1.1⁻¹, by fun_prop, fun ⟨⟨x, y⟩, h⟩ ↦ by
      have h' := (orbitRel_prod_iff x y).1 (Quotient.exact h)
      exact Prod.ext (by simp) (by simp [mul_assoc, h'])⟩

/-- The orbit space of the diagonal translation action of `ℝ` on `ℝ × ℝ` is
homeomorphic to `ℝ`. -/
theorem diagBase_homeomorph : Nonempty (diagBundle.base ≃ₜ Multiplicative ℝ) :=
  ⟨diagBaseHomeomorph⟩

/-- Under `BG ≃ₜ ℝ`, `π(2, 5) = 5 - 2 = 3` (additively). -/
theorem diagBaseHomeomorph_proj :
    diagBaseHomeomorph (diagBundle.proj ((Multiplicative.ofAdd 2, Multiplicative.ofAdd 5) :
      Multiplicative ℝ × Multiplicative ℝ)) = Multiplicative.ofAdd 3 := by
  change (Multiplicative.ofAdd (2 : ℝ))⁻¹ * Multiplicative.ofAdd 5 = Multiplicative.ofAdd 3
  rw [← ofAdd_neg, ← ofAdd_add]
  norm_num

/-- The base of `diagBundle` is `TopCat.of` of the orbit space of the
diagonal action. -/
theorem diagBundle_base_eq : diagBundle.base =
    TopCat.of (Quotient (MulAction.orbitRel (Multiplicative ℝ)
      (Multiplicative ℝ × Multiplicative ℝ))) :=
  rfl

/-- The projection of `diagBundle` is `TopCat.ofHom` of the quotient
map. -/
theorem diagBundle_proj_eq : diagBundle.proj =
    TopCat.ofHom ⟨Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) diagBundle.E),
      continuous_quotient_mk'⟩ :=
  rfl

/-- The fibres of `π : EG → BG` are exactly the `G`-orbits. -/
theorem proj_eq_proj_iff {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : UniversalPrincipalBundle G) (x y : P.E) :
    P.proj x = P.proj y ↔ ∃ g : G, g • x = y := by
  change Quotient.mk (MulAction.orbitRel G P.E) x = Quotient.mk _ y ↔ _
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩,
    fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩⟩

/-- Two points of one fibre of `π` differ by exactly one
group element, the value of the translation function. -/
theorem existsUnique_smul_eq_of_proj_eq {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : UniversalPrincipalBundle G) {x y : P.E}
    (h : P.proj x = P.proj y) : ∃! g : G, g • x = y := by
  obtain ⟨τ, -, hτ⟩ := P.exists_translation
  have hτ' : τ ⟨(x, y), h⟩ • x = y := hτ _
  refine ⟨τ ⟨(x, y), h⟩, hτ', fun g hg ↦ ?_⟩
  have := P.free ((τ ⟨(x, y), h⟩)⁻¹ * g) x (by rw [mul_smul, hg]; exact inv_smul_eq_iff.2 hτ'.symm)
  exact (inv_mul_eq_one.1 this).symm

/-- `π : EG → BG` is onto. -/
theorem surjective_proj {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : UniversalPrincipalBundle G) : Function.Surjective P.proj := fun b ↦
  Quotient.inductionOn b fun x ↦ ⟨x, rfl⟩

/-- `BG` is path connected, since `EG` is contractible. -/
theorem pathConnectedSpace_base {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : UniversalPrincipalBundle G) : PathConnectedSpace P.base :=
  inferInstanceAs (PathConnectedSpace (Quotient (MulAction.orbitRel G P.E)))

/-- For a nontrivial group `G` the total space of a universal bundle is not a
point. -/
theorem not_subsingleton_E {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nontrivial G] (P : UniversalPrincipalBundle G) : ¬ Subsingleton P.E := fun _ ↦ by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (P.free g ((ContractibleSpace.hequiv_unit P.E).some.invFun ()) (Subsingleton.elim _ _))

/-- `toPrincipalBundle` has the projection `π : EG → BG` of the universal bundle. -/
theorem toPrincipalBundle_proj {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : UniversalPrincipalBundle G) (x : P.E) :
    P.toPrincipalBundle.proj x = P.proj x :=
  rfl

/-- `toPrincipalBundle` acts on the right by `op g • x = g⁻¹ • x`, May's `x · g`. -/
theorem toPrincipalBundle_op_smul {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : UniversalPrincipalBundle G) (g : G) (x : P.E) :
    op g • (show P.toPrincipalBundle.E from x) = g⁻¹ • x :=
  rfl

/-- May's right action is `x · g = g⁻¹ • x`; on `diagBundle`,
`(2, 5) · 1 = (1, 4)` (additively). -/
theorem diagBundle_toPrincipalBundle_smul :
    op (Multiplicative.ofAdd (1 : ℝ)) • (show diagBundle.toPrincipalBundle.E from
      (Multiplicative.ofAdd 2, Multiplicative.ofAdd 5)) =
      (show diagBundle.toPrincipalBundle.E from
        (Multiplicative.ofAdd 1, Multiplicative.ofAdd 4)) := by
  refine Prod.ext ?_ ?_
  · change (Multiplicative.ofAdd (1 : ℝ))⁻¹ * Multiplicative.ofAdd 2 = Multiplicative.ofAdd 1
    rw [← ofAdd_neg, ← ofAdd_add]
    norm_num
  · change (Multiplicative.ofAdd (1 : ℝ))⁻¹ * Multiplicative.ofAdd 5 = Multiplicative.ofAdd 4
    rw [← ofAdd_neg, ← ofAdd_add]
    norm_num

/-- The fibres of `toPrincipalBundle` are the orbits of its right action, as
for the left action of the universal bundle. -/
theorem toPrincipalBundle_proj_eq_proj_iff {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : UniversalPrincipalBundle G) (x y : P.E) :
    P.toPrincipalBundle.proj x = P.toPrincipalBundle.proj y ↔
      ∃ g : G, op g • (show P.toPrincipalBundle.E from x) = y := by
  refine (proj_eq_proj_iff P x y).trans
    ⟨fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h]; exact congrArg (· • x) (inv_inv g)⟩,
      fun ⟨g, h⟩ ↦ ⟨g⁻¹, h⟩⟩

/-- The base of a universal bundle has an open, locally finite cover by sets over which the
projection has continuous sections: a cover by sets with sections alone would not be enough. -/
theorem exists_locallyFinite_localSection {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (P : UniversalPrincipalBundle G) :
    ∃ (ι : Type u) (U : ι → Set P.base), (∀ i, IsOpen (U i)) ∧ LocallyFinite U ∧
      (∀ b, ∃ i, b ∈ U i) ∧
        ∀ i, ∃ s : U i → P.E, Continuous s ∧ ∀ y, P.proj (s y) = y.1 := by
  obtain ⟨ρ, hρ⟩ := P.isNumerable
  refine ⟨_, fun e ↦ Function.support (ρ e),
    fun e ↦ isOpen_compl_singleton.preimage (ρ e).continuous, ρ.locallyFinite, fun b ↦ ?_,
    fun e ↦ ?_⟩
  · obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ b)
    exact ⟨i, hi.ne'⟩
  · have hsub : Function.support (ρ e) ⊆ e.1.baseSet := (subset_tsupport _).trans (hρ e)
    exact ⟨fun y ↦ e.1.toOpenPartialHomeomorph.symm (y.1, 1),
      e.1.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (continuous_subtype_val.prodMk continuous_const) fun y ↦ e.1.mem_target.2 (hsub y.2),
      fun y ↦ e.1.proj_symm_apply' (hsub y.2)⟩

/-- A discrete group acting on itself by left multiplication has a numerable orbit map: the
chart `x ↦ x⁻¹` carries `g⁻¹ • x` to the right translate by `g`.  For the permutations of three
letters this fixes the side of the multiplication. -/
theorem perm_isNumerable :
    letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    IsNumerable (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have : Subsingleton (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
      Quotient.sound ⟨x * y⁻¹, by simp [smul_eq_mul]⟩⟩
  exact .of_paracompactSpace (fun g x h ↦ mul_eq_right.1 h)
    (fun b ↦ ⟨Set.univ, isOpen_univ, trivial, fun _ ↦ 1, continuous_const,
      fun _ ↦ Subsingleton.elim _ _⟩)
    ⟨fun p ↦ p.1.2 * p.1.1⁻¹, continuous_of_discreteTopology,
      fun p ↦ inv_mul_cancel_right p.1.2 p.1.1⟩

end UniversalPrincipalBundle

namespace UniversalPrincipalBundleTerms

open MulOpposite

/-- The action of `ℤ` (written multiplicatively) on `ℝ` by integer translation,
`n • x = x + n`. -/
@[instance_reducible]
def intTranslation : MulAction (Multiplicative ℤ) ℝ where
  smul n x := x + ((Multiplicative.toAdd n : ℤ) : ℝ)
  one_smul x := by
    change x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = x
    simp
  mul_smul m n x := by
    change x + ((Multiplicative.toAdd (m * n) : ℤ) : ℝ) =
      x + ((Multiplicative.toAdd n : ℤ) : ℝ) + ((Multiplicative.toAdd m : ℤ) : ℝ)
    rw [toAdd_mul]; push_cast; ring

attribute [local instance] intTranslation

/-- Integer translation is jointly continuous (the group `ℤ` is discrete). -/
theorem continuousSMul_intTranslation : ContinuousSMul (Multiplicative ℤ) ℝ :=
  ⟨continuous_snd.add (((continuous_of_discreteTopology (f := fun n : ℤ ↦ (n : ℝ))).comp
    continuous_toAdd).comp continuous_fst)⟩

attribute [local instance] continuousSMul_intTranslation

/-- The translation action unfolded. -/
theorem smul_def (n : Multiplicative ℤ) (x : ℝ) :
    n • x = x + ((Multiplicative.toAdd n : ℤ) : ℝ) := rfl

/-- Two reals have the same image in `ℝ/ℤ` iff they differ by an integer. -/
theorem mk_eq_mk_iff (x y : ℝ) :
    Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ) x = Quotient.mk _ y ↔
      ∃ n : ℤ, x = y + n := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
    exact ⟨Multiplicative.toAdd g, hg.symm⟩
  · rintro ⟨n, rfl⟩
    exact Quotient.sound (MulAction.orbitRel_apply.2
      (MulAction.mem_orbit_iff.2 ⟨Multiplicative.ofAdd n, rfl⟩))

/-- The quotient map `ℝ → ℝ/ℤ` is injective on every open interval of length one. -/
theorem mk_injOn_Ioo (x : ℝ) :
    Set.InjOn (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ))
      (Set.Ioo (x - 1 / 2) (x + 1 / 2)) := by
  intro a ha b hb h
  obtain ⟨n, hn⟩ := (mk_eq_mk_iff a b).1 h
  have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [ha.1, ha.2, hb.1, hb.2]
  have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ha.1, ha.2, hb.1, hb.2]
  have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  have : n = 0 := by omega
  subst this
  simpa using hn

/-- The orbit space `ℝ/ℤ` is compact. -/
theorem realLineBundle_compactSpace_base :
    CompactSpace (Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ)) := by
  refine ⟨?_⟩
  have hsurj : (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ)) '' Set.Icc 0 1 =
      Set.univ := by
    refine Set.eq_univ_of_forall fun b ↦ ?_
    induction b using Quotient.inductionOn with
    | h x =>
    refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
    exact (mk_eq_mk_iff _ _).2 ⟨-⌊x⌋, by rw [Int.fract]; push_cast; ring⟩
  change IsCompact (Set.univ : Set (Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ)))
  rw [← hsurj]
  exact isCompact_Icc.image continuous_quotient_mk'

/-- Integer translation of `ℝ` is properly discontinuous: a compact set meets only finitely
many integer translates of another. -/
theorem properlyDiscontinuousSMul_intTranslation :
    ProperlyDiscontinuousSMul (Multiplicative ℤ) ℝ := by
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  obtain ⟨a₁, ha₁⟩ := hK.bddBelow
  obtain ⟨b₁, hb₁⟩ := hK.bddAbove
  obtain ⟨a₂, ha₂⟩ := hL.bddBelow
  obtain ⟨b₂, hb₂⟩ := hL.bddAbove
  refine ((Set.finite_Icc ⌊a₂ - b₁⌋ ⌈b₂ - a₁⌉).image Multiplicative.ofAdd).subset ?_
  rintro γ ⟨_, ⟨x, hx, rfl⟩, hy⟩
  have h1 : a₁ ≤ x := ha₁ hx
  have h2 : x ≤ b₁ := hb₁ hx
  have h3 : a₂ ≤ x + ((Multiplicative.toAdd γ : ℤ) : ℝ) := ha₂ hy
  have h4 : x + ((Multiplicative.toAdd γ : ℤ) : ℝ) ≤ b₂ := hb₂ hy
  refine ⟨Multiplicative.toAdd γ, ⟨?_, ?_⟩, ofAdd_toAdd γ⟩
  · exact (Int.floor_mono (by linarith :
      a₂ - b₁ ≤ ((Multiplicative.toAdd γ : ℤ) : ℝ))).trans_eq (Int.floor_intCast _)
  · exact (Int.ceil_intCast _).symm.trans_le (Int.ceil_mono (by linarith :
      ((Multiplicative.toAdd γ : ℤ) : ℝ) ≤ b₂ - a₁))

attribute [local instance] properlyDiscontinuousSMul_intTranslation

/-- The orbit space `ℝ/ℤ` is Hausdorff. -/
theorem realLineBundle_t2Space_base :
    T2Space (Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ)) := by
  infer_instance

/-- Integer translation of `ℝ` is free. -/
theorem free_intTranslation (g : Multiplicative ℤ) (x : ℝ) (h : g • x = x) : g = 1 := by
  rw [smul_def, add_eq_left] at h
  have : Multiplicative.toAdd g = 0 := by exact_mod_cast h
  exact this

/-- The orbit map `ℝ → ℝ/ℤ` has a local section over the image of an interval of length one. -/
theorem exists_localSection_intTranslation (b : Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ)) :
    ∃ U : Set (Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ)), IsOpen U ∧ b ∈ U ∧
      ∃ s : U → ℝ, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1 := by
  induction b using Quotient.inductionOn with
  | h x =>
  let I := Set.Ioo (x - 1 / 2) (x + 1 / 2)
  let f : I → Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ) :=
    fun t ↦ Quotient.mk _ t.1
  have hc : Continuous f := continuous_quotient_mk'.comp continuous_subtype_val
  have hinj : Function.Injective f := fun a b h ↦
    Subtype.ext (mk_injOn_Ioo x a.2 b.2 h)
  have ho : IsOpenMap f :=
    (isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := ℝ)).comp
      isOpen_Ioo.isOpenMap_subtype_val
  have he : Topology.IsOpenEmbedding f :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj ho
  have hx : x ∈ I := ⟨by linarith, by linarith⟩
  refine ⟨Set.range f, he.isOpen_range, ⟨⟨x, hx⟩, rfl⟩,
    fun y ↦ (he.isEmbedding.toHomeomorph.symm y).1,
    continuous_subtype_val.comp (Homeomorph.continuous _), fun y ↦ ?_⟩
  exact congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply y)

/-- Translation by integers has a continuous translation function. -/
theorem exists_translation_intTranslation : ∃ τ : {p : ℝ × ℝ //
    Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ) p.1 = Quotient.mk _ p.2} →
      Multiplicative ℤ, Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2 := by
  let g : {p : ℝ × ℝ // Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ) p.1 =
      Quotient.mk _ p.2} → ℤ := fun p ↦ round (p.1.2 - p.1.1)
  have hg : ∀ p, ((g p : ℤ) : ℝ) = p.1.2 - p.1.1 := by
    rintro ⟨⟨a, b⟩, h⟩
    obtain ⟨n, hn⟩ := (mk_eq_mk_iff a b).1 h
    have : b - a = ((-n : ℤ) : ℝ) := by push_cast; linarith
    change ((round (b - a) : ℤ) : ℝ) = b - a
    rw [this, round_intCast]
  have hgc : Continuous g := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ g = fun p ↦ p.1.2 - p.1.1 := funext hg
    rw [this]
    fun_prop
  refine ⟨fun p ↦ Multiplicative.ofAdd (g p), continuous_ofAdd.comp hgc, fun p ↦ ?_⟩
  change p.1.1 + ((g p : ℤ) : ℝ) = p.1.2
  rw [hg]; ring

/-- The universal covering `ℤ → ℝ → ℝ/ℤ`: the real line with the free action of `ℤ` by integer
translation, a universal principal `ℤ`-bundle over the circle. -/
noncomputable def realLineBundle : UniversalPrincipalBundle (Multiplicative ℤ) where
  E := ℝ
  free := free_intTranslation
  isNumerable :=
    haveI := realLineBundle_t2Space_base
    haveI := realLineBundle_compactSpace_base
    .of_paracompactSpace free_intTranslation exists_localSection_intTranslation
      exists_translation_intTranslation

/-- The orbit map `ℝ → ℝ/ℤ` has a numerable cover by equivariant trivialisations, though it has
no global section. -/
theorem realLine_isNumerable : UniversalPrincipalBundle.IsNumerable (Multiplicative ℤ) ℝ :=
  realLineBundle.isNumerable

/-- The base `ℝ/ℤ` of `realLineBundle` is not a point, `[0] ≠ [1/2]`. -/
theorem realLineBundle_base_ne :
    (realLineBundle.proj (0 : ℝ) : realLineBundle.base) ≠ realLineBundle.proj (1 / 2 : ℝ) := by
  intro h
  obtain ⟨n, hn⟩ := (mk_eq_mk_iff 0 (1 / 2)).1 h
  have h2 : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- The projection `ℝ → ℝ/ℤ` identifies `0` and `1`, so the fibre over a point is
not a single point (the group is not trivial). -/
theorem realLineBundle_proj_zero_eq_one :
    (realLineBundle.proj (0 : ℝ) : realLineBundle.base) = realLineBundle.proj (1 : ℝ) :=
  (mk_eq_mk_iff 0 1).2 ⟨-1, by norm_num⟩

/-- The orbit space `ℝ/ℤ` of integer translation is homeomorphic to Mathlib's circle
`AddCircle 1 = ℝ ⧸ ℤ`: both are quotients of `ℝ` by the same relation. -/
noncomputable def orbitSpaceHomeomorphAddCircle :
    Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ) ≃ₜ AddCircle (1 : ℝ) where
  toFun := Quotient.lift (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) fun a b h ↦ by
    obtain ⟨n, hn⟩ := (mk_eq_mk_iff a b).1 (Quotient.sound h)
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n, ?_⟩)
    rw [hn, zsmul_eq_mul]; push_cast; ring
  invFun := Quotient.lift (s := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)))
    (fun x : ℝ ↦ Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ) x) fun a b h ↦ by
      obtain ⟨k, hk⟩ :=
        AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 h)
      rw [zsmul_eq_mul, mul_one] at hk
      exact (mk_eq_mk_iff a b).2 ⟨-k, by push_cast; linarith⟩
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  continuous_toFun := Continuous.quotient_lift continuous_quotient_mk' _
  continuous_invFun := Continuous.quotient_lift continuous_quotient_mk' _

/-- The classifying space of `realLineBundle` is the circle: `Bℤ ≃ₜ ℝ ⧸ ℤ` (May's `K(ℤ, 1)`). -/
theorem realLineBundle_base_homeomorph : Nonempty (realLineBundle.base ≃ₜ AddCircle (1 : ℝ)) :=
  ⟨orbitSpaceHomeomorphAddCircle⟩

/-- Under the identification `Bℤ ≃ₜ AddCircle 1`, the projection of `realLineBundle` is the
quotient map `ℝ → ℝ ⧸ ℤ`. -/
theorem realLineBundle_proj_eq (x : ℝ) :
    orbitSpaceHomeomorphAddCircle (realLineBundle.proj x) = (x : AddCircle (1 : ℝ)) := rfl

/-- The circle `U(1)` is not simply connected: the lift of `t ↦ exp (2π t)` through the covering
`Circle.exp : ℝ → U(1)` ends at `2π`, the lift of the constant loop at `0`. -/
theorem not_simplyConnectedSpace_circle : ¬ SimplyConnectedSpace Circle := by
  intro _
  let γ : Path (1 : Circle) 1 :=
    { toFun := fun t => Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : (Path.refl (1 : Circle)).toContinuousMap.HomotopicRel γ.toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic _ _
  have key := IsCoveringMap.liftPath_apply_one_eq_of_homotopicRel Circle.isCoveringMap_exp h 0
    (by simp) (by simp [γ])
  have hγ : (⟨fun t => 2 * Real.pi * t, by fun_prop⟩ : C(unitInterval, ℝ)) =
      IsCoveringMap.liftPath Circle.isCoveringMap_exp γ.toContinuousMap 0 (by simp [γ]) := by
    rw [IsCoveringMap.eq_liftPath_iff']
    exact ⟨funext fun _ => rfl, by simp⟩
  have hc : IsCoveringMap.liftPath Circle.isCoveringMap_exp
      (Path.refl (1 : Circle)).toContinuousMap 0 (by simp) = .const unitInterval 0 :=
    IsCoveringMap.liftPath_const Circle.isCoveringMap_exp (by simp)
  rw [← hγ, hc] at key
  simp [Real.pi_ne_zero] at key

/-- Separation: the classifying space `Bℤ = ℝ/ℤ` of `realLineBundle` is not contractible (it is
the circle, which is not simply connected). -/
theorem realLineBundle_not_contractibleSpace_base : ¬ ContractibleSpace realLineBundle.base := by
  intro h
  have e : realLineBundle.base ≃ₜ Circle :=
    orbitSpaceHomeomorphAddCircle.trans (AddCircle.homeomorphCircle one_ne_zero)
  have : ContractibleSpace Circle := e.symm.contractibleSpace
  exact not_simplyConnectedSpace_circle inferInstance

open scoped InnerProductSpace ComplexConjugate

/-- The Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The unit sphere `S(ℓ²)` of `ℓ²(ℕ, ℂ)`. -/
abbrev Sph : Type := Metric.sphere (0 : L2) 1

/-- The coordinates of the unilateral shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
def shiftFun (x : L2) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

/-- The shifted sequence is square-summable. -/
theorem memℓp_shiftFun (x : L2) : Memℓp (shiftFun x) 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hx := (memℓp_gen_iff hp).1 (lp.memℓp x)
  exact (summable_nat_add_iff 1).1 hx

/-- The unilateral shift on `ℓ²(ℕ, ℂ)`. -/
def shift (x : L2) : L2 := ⟨shiftFun x, memℓp_shiftFun x⟩

/-- The shift vanishes in coordinate `0`. -/
@[simp] theorem shift_zero_apply (x : L2) : shift x 0 = 0 := rfl
/-- The shift moves coordinate `n` to `n + 1`. -/
@[simp] theorem shift_succ_apply (x : L2) (n : ℕ) : shift x (n + 1) = x n := rfl

/-- The shift preserves the inner product. -/
theorem inner_shift (x y : L2) : ⟪shift x, shift y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hs : Summable fun i ↦ ⟪shift x i, shift y i⟫_ℂ := lp.summable_inner (shift x) (shift y)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hs.tsum_eq_zero_add]
  change ⟪(0 : ℂ), 0⟫_ℂ + ∑' n, ⟪x n, y n⟫_ℂ = _
  rw [inner_zero_left, zero_add]

/-- The shift is norm-preserving. -/
theorem norm_shift (x : L2) : ‖shift x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_shift]

/-- The shift is additive on differences. -/
theorem shift_sub (x y : L2) : shift x - shift y = shift (x - y) := by
  refine lp.ext (funext fun n ↦ ?_)
  cases n <;> simp

/-- The shift is continuous (it is an isometry). -/
theorem continuous_shift : Continuous shift :=
  (Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, shift_sub, norm_shift]).continuous

/-- The base point `e₀ = (1, 0, 0, …)`. -/
noncomputable def e0 : L2 := lp.single 2 0 1

/-- The base point `e₀` is a unit vector. -/
theorem norm_e0 : ‖e0‖ = 1 := by
  rw [e0, lp.norm_single (by norm_num)]; simp

/-- The base point `e₀` on the sphere. -/
noncomputable def e0S : Sph := ⟨e0, by rw [mem_sphere_zero_iff_norm, norm_e0]⟩

/-- Scalar multiplication of the circle `U(1)` on the unit sphere of `ℓ²(ℕ, ℂ)`. -/
@[instance_reducible]
noncomputable def circleSphereAction : MulAction Circle Sph where
  smul z x := ⟨(z : ℂ) • (x : L2), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul,
      ← mem_sphere_zero_iff_norm]; exact x.2⟩
  one_smul x := Subtype.ext (one_smul ℂ (x : L2))
  mul_smul z w x := Subtype.ext (by
    change ((z * w : Circle) : ℂ) • (x : L2) = (z : ℂ) • (w : ℂ) • (x : L2)
    rw [Circle.coe_mul, mul_smul])

attribute [local instance] circleSphereAction

/-- The circle action on the sphere is scalar multiplication in `ℓ²`. -/
theorem coe_smul (z : Circle) (x : Sph) : ((z • x : Sph) : L2) = (z : ℂ) • (x : L2) := rfl

/-- Scalar multiplication of `U(1)` on the sphere is jointly continuous. -/
theorem continuousSMul_circleSphere : ContinuousSMul Circle Sph :=
  ⟨Continuous.subtype_mk (((continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)) _⟩

attribute [local instance] continuousSMul_circleSphere

/-- Normalise a never-vanishing family of vectors onto the unit sphere. -/
noncomputable def normalizeMap {X : Type} [TopologicalSpace X] (F : X → L2) (hF : Continuous F)
    (hne : ∀ p, F p ≠ 0) : C(X, Sph) where
  toFun p := ⟨((‖F p‖⁻¹ : ℝ) : ℂ) • F p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne p))]⟩
  continuous_toFun := by
    have h1 : Continuous fun p ↦ ((‖F p‖⁻¹ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_norm.comp hF).inv₀
        fun p ↦ norm_ne_zero_iff.2 (hne p))
    have h2 : Continuous fun p ↦ ((‖F p‖⁻¹ : ℝ) : ℂ) • F p := h1.smul hF
    exact h2.subtype_mk _

/-- Normalising a unit vector does nothing. -/
theorem normalizeMap_of_norm {X : Type} [TopologicalSpace X] (F : X → L2) (hF : Continuous F)
    (hne : ∀ p, F p ≠ 0) (p : X) (h : ‖F p‖ = 1) : (normalizeMap F hF hne p : L2) = F p := by
  change ((‖F p‖⁻¹ : ℝ) : ℂ) • F p = F p
  rw [h]; simp

/-- A vector of `ℓ²` with all coordinates zero is zero. -/
theorem eq_zero_of_coord {x : L2} (h : ∀ n, x n = 0) : x = 0 :=
  lp.ext (funext fun n ↦ by rw [h n, lp.coeFn_zero]; rfl)

/-- Points of the unit sphere are nonzero vectors. -/
theorem sph_ne_zero (x : Sph) : (x : L2) ≠ 0 := by
  intro h; have := x.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; norm_num at this

/-- The segment from `x` to its shift. -/
noncomputable def seg1 (p : unitInterval × Sph) : L2 :=
  (((1 - (p.1 : ℝ)) : ℝ) : ℂ) • (p.2 : L2) + (((p.1 : ℝ)) : ℂ) • shift p.2

/-- The segment from `x` to its shift never passes through `0`. -/
theorem seg1_ne (p : unitInterval × Sph) : seg1 p ≠ 0 := by
  intro h
  have hc : ∀ n, seg1 p n = 0 := fun n ↦ by rw [h]; rfl
  have c0 := hc 0
  have cs : ∀ n, seg1 p (n + 1) = 0 := fun n ↦ hc (n + 1)
  simp only [seg1, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    shift_zero_apply, shift_succ_apply, mul_zero, add_zero] at c0 cs
  apply sph_ne_zero p.2
  apply eq_zero_of_coord
  by_cases ht : (p.1 : ℝ) = 1
  · intro n; have := cs n; rw [ht] at this; simpa using this
  · have h1 : ((1 - (p.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, sub_ne_zero]; exact Ne.symm ht
    intro n
    induction n with
    | zero => exact (mul_eq_zero.1 c0).resolve_left h1
    | succ n ih =>
      have := cs n; rw [ih, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left h1

/-- The segment from `x` to its shift depends continuously on the time and on `x`. -/
theorem continuous_seg1 : Continuous seg1 :=
  ((Complex.continuous_ofReal.comp (continuous_const.sub
    (continuous_subtype_val.comp continuous_fst))).smul
    (continuous_subtype_val.comp continuous_snd)).add
  ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_shift.comp (continuous_subtype_val.comp continuous_snd)))

/-- The shift restricted to the sphere. -/
noncomputable def shiftS : C(Sph, Sph) :=
  ⟨fun x ↦ ⟨shift x, mem_sphere_zero_iff_norm.2 ((norm_shift x).trans
    (mem_sphere_zero_iff_norm.1 x.2))⟩,
    Continuous.subtype_mk (continuous_shift.comp continuous_subtype_val) _⟩

/-- The segment from the shift of `x` to `e₀`. -/
noncomputable def seg2 (p : unitInterval × Sph) : L2 :=
  (((1 - (p.1 : ℝ)) : ℝ) : ℂ) • shift p.2 + (((p.1 : ℝ)) : ℂ) • e0

/-- The segment from the shift of `x` to `e₀` never passes through `0`. -/
theorem seg2_ne (p : unitInterval × Sph) : seg2 p ≠ 0 := by
  intro h
  have hc : ∀ n, seg2 p n = 0 := fun n ↦ by rw [h]; rfl
  have c0 := hc 0
  have cs : ∀ n, seg2 p (n + 1) = 0 := fun n ↦ hc (n + 1)
  simp only [seg2, e0, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    shift_zero_apply, shift_succ_apply, mul_zero, zero_add, lp.single_apply] at c0 cs
  simp only [Pi.single_eq_same, mul_one, Complex.ofReal_eq_zero] at c0
  apply sph_ne_zero p.2
  apply eq_zero_of_coord
  intro n
  have := cs n
  simp [c0] at this
  exact this

/-- The segment from the shift of `x` to `e₀` is continuous. -/
theorem continuous_seg2 : Continuous seg2 :=
  ((Complex.continuous_ofReal.comp (continuous_const.sub
    (continuous_subtype_val.comp continuous_fst))).smul
    (continuous_shift.comp (continuous_subtype_val.comp continuous_snd))).add
  ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
    continuous_const)

/-- The unit sphere of `ℓ²(ℕ, ℂ)` is contractible: the identity is homotopic to the shift by
normalised segments, and the shift to the constant map at `e₀`, because the shift misses the
first coordinate. -/
theorem contractibleSpace_sph : ContractibleSpace Sph := by
  rw [contractible_iff_id_nullhomotopic]
  let H1 : ContinuousMap.Homotopy (ContinuousMap.id Sph) shiftS :=
    { toContinuousMap := normalizeMap seg1 continuous_seg1 seg1_ne
      map_zero_left := fun x ↦ Subtype.ext (by
        change ((normalizeMap seg1 continuous_seg1 seg1_ne (0, x) : Sph) : L2) = _
        rw [normalizeMap_of_norm _ _ _ _ (by simp [seg1])]
        simp [seg1])
      map_one_left := fun x ↦ Subtype.ext (by
        change ((normalizeMap seg1 continuous_seg1 seg1_ne (1, x) : Sph) : L2) = _
        rw [normalizeMap_of_norm _ _ _ _ (by
          simp [seg1, norm_shift])]
        simp [seg1, shiftS]) }
  let H2 : ContinuousMap.Homotopy shiftS (ContinuousMap.const Sph e0S) :=
    { toContinuousMap := normalizeMap seg2 continuous_seg2 seg2_ne
      map_zero_left := fun x ↦ Subtype.ext (by
        change ((normalizeMap seg2 continuous_seg2 seg2_ne (0, x) : Sph) : L2) = _
        rw [normalizeMap_of_norm _ _ _ _ (by
          simp [seg2, norm_shift])]
        simp [seg2, shiftS])
      map_one_left := fun x ↦ Subtype.ext (by
        change ((normalizeMap seg2 continuous_seg2 seg2_ne (1, x) : Sph) : L2) = _
        rw [normalizeMap_of_norm _ _ _ _ (by simp [seg2, norm_e0])]
        simp [seg2, e0S]) }
  exact ⟨e0S, (ContinuousMap.Homotopic.trans ⟨H1⟩ ⟨H2⟩)⟩

attribute [local instance] contractibleSpace_sph

/-- Two points of the sphere in one orbit differ by a scalar in `U(1)`. -/
theorem exists_smul_of_mk_eq {y y' : Sph}
    (h : (Quotient.mk (MulAction.orbitRel Circle Sph) y) = Quotient.mk _ y') :
    ∃ g : Circle, g • y' = y :=
  MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))

/-- The chosen representative of the orbit of `y` is a phase multiple of `y`. -/
theorem out_mk (y : Sph) :
    ∃ g : Circle, (Quotient.mk (MulAction.orbitRel Circle Sph) y).out = g • y :=
  let ⟨g, hg⟩ := exists_smul_of_mk_eq (Quotient.out_eq (Quotient.mk _ y))
  ⟨g, hg.symm⟩

/-- The inner product with a phase multiple. -/
theorem inner_smul_eq (x : L2) (g : Circle) (y : Sph) :
    ⟪x, ((g • y : Sph) : L2)⟫_ℂ = (g : ℂ) * ⟪x, (y : L2)⟫_ℂ := by
  rw [coe_smul, inner_smul_right]

/-- The modulus `|⟪x, y⟫|` depends only on the orbit of `y`. -/
theorem norm_inner_smul (x : L2) (g : Circle) (y : Sph) :
    ‖⟪x, ((g • y : Sph) : L2)⟫_ℂ‖ = ‖⟪x, (y : L2)⟫_ℂ‖ := by
  rw [inner_smul_eq, norm_mul, Circle.norm_coe, one_mul]

/-- A unit vector has `⟪y, y⟫ = 1`. -/
theorem inner_self_sph (y : Sph) : ⟪(y : L2), (y : L2)⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.1 y.2]; simp

/-- For `z ∈ U(1)`, `conj z * z = 1`. -/
theorem conj_mul_circle (g : Circle) : conj (g : ℂ) * g = 1 := by
  rw [Complex.conj_mul', Circle.norm_coe]; simp

/-- The phase `conj ⟪x₀, y⟫ / |⟪x₀, y⟫|` of a point `y` of the sphere relative to `x₀`. -/
noncomputable def phase (x₀ : L2) (y : Sph) (h : ⟪x₀, (y : L2)⟫_ℂ ≠ 0) : Circle :=
  ⟨conj ⟪x₀, (y : L2)⟫_ℂ / (‖⟪x₀, (y : L2)⟫_ℂ‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 h)])⟩

/-- The phase-normalised representative of `y`, with `⟪x₀, sec y⟫ > 0`. -/
noncomputable def sec (x₀ : L2) (y : {y : Sph // ⟪x₀, (y : L2)⟫_ℂ ≠ 0}) : Sph :=
  phase x₀ y.1 y.2 • y.1

/-- The phase-normalised representative depends only on the orbit. -/
theorem sec_eq (x₀ : L2) {y y' : Sph} (hy : ⟪x₀, (y : L2)⟫_ℂ ≠ 0)
    (hy' : ⟪x₀, (y' : L2)⟫_ℂ ≠ 0)
    (h : (Quotient.mk (MulAction.orbitRel Circle Sph) y) = Quotient.mk _ y') :
    sec x₀ ⟨y, hy⟩ = sec x₀ ⟨y', hy'⟩ := by
  obtain ⟨g, rfl⟩ := exists_smul_of_mk_eq h
  apply Subtype.ext
  change (conj ⟪x₀, ((g • y' : Sph) : L2)⟫_ℂ / (‖⟪x₀, ((g • y' : Sph) : L2)⟫_ℂ‖ : ℂ)) •
      (g : ℂ) • (y' : L2) =
    (conj ⟪x₀, (y' : L2)⟫_ℂ / (‖⟪x₀, (y' : L2)⟫_ℂ‖ : ℂ)) • (y' : L2)
  rw [norm_inner_smul, inner_smul_eq, smul_smul, map_mul]
  congr 1
  rw [show conj (g : ℂ) * conj ⟪x₀, (y' : L2)⟫_ℂ / (‖⟪x₀, (y' : L2)⟫_ℂ‖ : ℂ) * g =
    (conj (g : ℂ) * g) * (conj ⟪x₀, (y' : L2)⟫_ℂ / (‖⟪x₀, (y' : L2)⟫_ℂ‖ : ℂ)) by ring,
    conj_mul_circle, one_mul]

/-- The phase-normalised representative depends continuously on the point. -/
theorem continuous_sec (x₀ : L2) : Continuous (sec x₀) := by
  have hw : Continuous fun y : {y : Sph // ⟪x₀, (y : L2)⟫_ℂ ≠ 0} ↦ ⟪x₀, ((y.1 : Sph) : L2)⟫_ℂ :=
    continuous_const.inner (continuous_subtype_val.comp continuous_subtype_val)
  have hp : Continuous fun y : {y : Sph // ⟪x₀, (y : L2)⟫_ℂ ≠ 0} ↦
      conj ⟪x₀, ((y.1 : Sph) : L2)⟫_ℂ / (‖⟪x₀, ((y.1 : Sph) : L2)⟫_ℂ‖ : ℂ) :=
    (Complex.continuous_conj.comp hw).div
      (Complex.continuous_ofReal.comp (continuous_norm.comp hw)) fun y ↦ by
        rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]; exact y.2
  refine continuous_induced_rng.2 ?_
  exact hp.smul (continuous_subtype_val.comp continuous_subtype_val)

/-- The phase-normalised representative lies in the same orbit. -/
theorem mk_sec (x₀ : L2) (y : {y : Sph // ⟪x₀, (y : L2)⟫_ℂ ≠ 0}) :
    Quotient.mk (MulAction.orbitRel Circle Sph) (sec x₀ y) = Quotient.mk _ y.1 :=
  Quotient.sound (MulAction.mem_orbit y.1 _)

/-- The open set of orbits not orthogonal to `x₀`. -/
def goodSet (x₀ : L2) : Set (Quotient (MulAction.orbitRel Circle Sph)) :=
  {q | ⟪x₀, (q.out : L2)⟫_ℂ ≠ 0}

/-- Whether an orbit is orthogonal to `x₀` can be read on any representative. -/
theorem inner_out_ne_iff (x₀ : L2) (y : Sph) :
    ⟪x₀, ((Quotient.mk (MulAction.orbitRel Circle Sph) y).out : L2)⟫_ℂ ≠ 0 ↔
      ⟪x₀, (y : L2)⟫_ℂ ≠ 0 := by
  obtain ⟨g, hg⟩ := out_mk y
  rw [hg, ← norm_ne_zero_iff, norm_inner_smul, norm_ne_zero_iff]

/-- The orbits not orthogonal to `x₀` form an open set of `P(ℓ²)`. -/
theorem isOpen_goodSet (x₀ : L2) : IsOpen (goodSet x₀) := by
  rw [← (isQuotientMap_quotient_mk' (s := MulAction.orbitRel Circle Sph)).isOpen_preimage]
  convert isOpen_ne_fun (continuous_const.inner continuous_subtype_val)
    (continuous_const (y := (0 : ℂ))) using 1
  exact Set.ext fun y ↦ inner_out_ne_iff x₀ y

/-- `U(1)` acts freely on the unit sphere. -/
theorem free_circle (g : Circle) (x : Sph) (h : g • x = x) : g = 1 := by
  have h' : ((g : ℂ) - 1) • (x : L2) = 0 := by
    rw [sub_smul, one_smul, ← coe_smul, h, sub_self]
  rcases smul_eq_zero.1 h' with h1 | h1
  · exact Circle.coe_eq_one.1 (sub_eq_zero.1 h1)
  · exact absurd h1 (sph_ne_zero x)

/-- On pairs of points in one orbit, `⟪x, y⟫` lies on the unit circle. -/
theorem norm_inner_orbit {x y : Sph}
    (h : Quotient.mk (MulAction.orbitRel Circle Sph) x = Quotient.mk _ y) :
    ⟪(x : L2), (y : L2)⟫_ℂ ∈ Metric.sphere (0 : ℂ) 1 := by
  obtain ⟨g, rfl⟩ := exists_smul_of_mk_eq h
  rw [mem_sphere_zero_iff_norm, coe_smul, inner_smul_left, inner_self_sph, mul_one,
    Complex.norm_conj, Circle.norm_coe]

/-- The translation function `τ(x, y) = ⟪x, y⟫` on pairs of points in one orbit. -/
noncomputable def transl (p : {p : Sph × Sph // Quotient.mk (MulAction.orbitRel Circle Sph) p.1 =
    Quotient.mk _ p.2}) : Circle :=
  ⟨⟪(p.1.1 : L2), (p.1.2 : L2)⟫_ℂ, norm_inner_orbit p.2⟩

/-- The translation function moves `x` to `y`: `⟪x, y⟫ • x = y`. -/
theorem transl_smul (p : {p : Sph × Sph // Quotient.mk (MulAction.orbitRel Circle Sph) p.1 =
    Quotient.mk _ p.2}) : transl p • p.1.1 = p.1.2 := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  obtain ⟨g, hg⟩ := exists_smul_of_mk_eq h
  replace hg : g • y = x := hg
  apply Subtype.ext
  change ⟪(x : L2), (y : L2)⟫_ℂ • (x : L2) = (y : L2)
  rw [← hg, coe_smul, inner_smul_left, inner_self_sph, mul_one, smul_smul, conj_mul_circle,
    one_smul]

/-- The translation function is continuous. -/
theorem continuous_transl : Continuous transl := by
  refine continuous_induced_rng.2 ?_
  exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).inner
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))

/-- The rank-one operator `x ↦ ⟪y, x⟫ • y`. -/
noncomputable def proj1 (y : L2) : L2 →L[ℂ] L2 := (innerSL ℂ y).smulRight y

/-- The rank-one operator evaluated. -/
theorem proj1_apply (y x : L2) : proj1 y x = ⟪y, x⟫_ℂ • y := by
  simp [proj1, innerSL_apply_apply]

/-- The rank-one operator depends continuously on `y`. -/
theorem continuous_proj1 : Continuous proj1 := by
  have h : proj1 = fun y ↦ ContinuousLinearMap.smulRightL ℂ L2 L2 (innerSL ℂ y) y := by
    funext y; ext x; simp [proj1]
  rw [h]
  exact ((ContinuousLinearMap.smulRightL ℂ L2 L2).continuous.comp
    (innerSL ℂ (E := L2)).continuous).clm_apply continuous_id

/-- The rank-one operator depends only on the orbit of `y`. -/
theorem proj1_smul (g : Circle) (y : Sph) : proj1 ((g • y : Sph) : L2) = proj1 (y : L2) := by
  ext x
  rw [proj1_apply, proj1_apply, coe_smul, inner_smul_left, smul_smul,
    show conj (g : ℂ) * ⟪(y : L2), x⟫_ℂ * g = ⟪(y : L2), x⟫_ℂ * (conj (g : ℂ) * g) by ring,
    conj_mul_circle, mul_one]

/-- The map `P(ℓ²) → L(ℓ²)`, `[y] ↦ ⟪y, ·⟫ y`. -/
noncomputable def Phi : Quotient (MulAction.orbitRel Circle Sph) → (L2 →L[ℂ] L2) :=
  Quotient.lift (fun y : Sph ↦ proj1 (y : L2)) fun a b h ↦ by
    obtain ⟨g, rfl⟩ := h
    exact proj1_smul g b

/-- `Phi` is continuous. -/
theorem continuous_Phi : Continuous Phi :=
  Continuous.quotient_lift (continuous_proj1.comp continuous_subtype_val) _

/-- Normalise a vector (`e₀` for the zero vector). -/
noncomputable def nrm (v : L2) : Sph := by
  classical
  exact if h : v = 0 then e0S else ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- Normalisation is continuous away from `0`. -/
theorem continuousAt_nrm {v : L2} (hv : v ≠ 0) : ContinuousAt nrm v := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have hc : ContinuousAt (fun w : L2 ↦ ((‖w‖⁻¹ : ℝ) : ℂ) • w) v :=
    ((Complex.continuous_ofReal.continuousAt).comp
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv))).smul continuousAt_id
  refine hc.congr (Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hv)
    fun w hw ↦ ?_)
  have hw' : w ≠ 0 := hw
  simp [nrm, hw']

/-- From `Phi q` one recovers `q` by normalising `Phi q x₀`, whenever it is nonzero. -/
theorem mk_nrm_Phi (x₀ : L2) (q : Quotient (MulAction.orbitRel Circle Sph))
    (h : Phi q x₀ ≠ 0) : Quotient.mk _ (nrm (Phi q x₀)) = q := by
  induction q using Quotient.inductionOn with
  | h y =>
  change proj1 (y : L2) x₀ ≠ 0 at h
  change Quotient.mk _ (nrm (proj1 (y : L2) x₀)) = Quotient.mk _ y
  rw [proj1_apply] at h ⊢
  have hc : ⟪(y : L2), x₀⟫_ℂ ≠ 0 := fun h0 ↦ h (by rw [h0, zero_smul])
  have hn : ‖⟪(y : L2), x₀⟫_ℂ • (y : L2)‖ = ‖⟪(y : L2), x₀⟫_ℂ‖ := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one]
  let g : Circle := ⟨((‖⟪(y : L2), x₀⟫_ℂ‖⁻¹ : ℝ) : ℂ) * ⟪(y : L2), x₀⟫_ℂ,
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)])⟩
  have : nrm (⟪(y : L2), x₀⟫_ℂ • (y : L2)) = g • y := by
    apply Subtype.ext
    simp only [nrm, dif_neg h]
    rw [coe_smul]
    change ((‖⟪(y : L2), x₀⟫_ℂ • (y : L2)‖⁻¹ : ℝ) : ℂ) • ⟪(y : L2), x₀⟫_ℂ • (y : L2) =
      (((‖⟪(y : L2), x₀⟫_ℂ‖⁻¹ : ℝ) : ℂ) * ⟪(y : L2), x₀⟫_ℂ) • (y : L2)
    rw [hn, mul_smul]
  rw [this]
  exact Quotient.sound (MulAction.mem_orbit y g)

/-- `Phi q` does not kill a representative of `q`. -/
theorem Phi_out_ne (q : Quotient (MulAction.orbitRel Circle Sph)) :
    Phi q (q.out : L2) ≠ 0 := by
  have : Phi q = proj1 (q.out : L2) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  rw [this, proj1_apply, inner_self_sph, one_smul]
  exact sph_ne_zero _

/-- `Phi` is injective. -/
theorem injective_Phi : Function.Injective Phi := fun q q' h ↦
  calc q = Quotient.mk _ (nrm (Phi q (q.out : L2))) := (mk_nrm_Phi _ q (Phi_out_ne q)).symm
    _ = Quotient.mk _ (nrm (Phi q' (q.out : L2))) := by rw [h]
    _ = q' := mk_nrm_Phi _ q' (h ▸ Phi_out_ne q)

/-- `Phi` is inducing: near `q`, normalising `T q.out` is a continuous inverse. -/
theorem isInducing_Phi : Topology.IsInducing Phi := by
  rw [Topology.isInducing_iff_nhds]
  intro q
  refine le_antisymm (continuous_Phi.tendsto q).le_comap ?_
  intro V hV
  let x₀ : L2 := (q.out : L2)
  have hq : Phi q x₀ ≠ 0 := Phi_out_ne q
  let θ : (L2 →L[ℂ] L2) → Quotient (MulAction.orbitRel Circle Sph) :=
    fun T ↦ Quotient.mk _ (nrm (T x₀))
  have hev : Continuous fun T : L2 →L[ℂ] L2 ↦ T x₀ := continuous_id.clm_apply continuous_const
  have hθ : ContinuousAt θ (Phi q) :=
    continuous_quotient_mk'.continuousAt.comp
      (ContinuousAt.comp (f := fun T : L2 →L[ℂ] L2 ↦ T x₀) (continuousAt_nrm hq)
        hev.continuousAt)
  have hθq : θ (Phi q) = q := mk_nrm_Phi x₀ q hq
  have h1 : θ ⁻¹' V ∈ nhds (Phi q) := hθ (hθq.symm ▸ hV)
  have h2 : {T : L2 →L[ℂ] L2 | T x₀ ≠ 0} ∈ nhds (Phi q) :=
    (isOpen_ne_fun hev continuous_const).mem_nhds hq
  refine Filter.mem_comap.2 ⟨_, Filter.inter_mem h1 h2, fun q' hq' ↦ ?_⟩
  have := mk_nrm_Phi x₀ q' hq'.2
  rw [← this]
  exact hq'.1

/-- `P(ℓ²)`, the orbit space of the sphere, is metrizable (unlike the CW colimit `ℂP^∞`). -/
theorem metrizableSpace_base :
    TopologicalSpace.MetrizableSpace (Quotient (MulAction.orbitRel Circle Sph)) :=
  (Topology.IsEmbedding.mk isInducing_Phi injective_Phi).metrizableSpace

/-- The orbit map of the sphere has a phase-normalised section over the orbits not orthogonal to
a given point. -/
theorem exists_localSection_circle (b : Quotient (MulAction.orbitRel Circle Sph)) :
    ∃ U : Set (Quotient (MulAction.orbitRel Circle Sph)), IsOpen U ∧ b ∈ U ∧
      ∃ s : U → Sph, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1 := by
  let x₀ : L2 := (b.out : L2)
  have hb : b ∈ goodSet x₀ := by
    change ⟪x₀, (b.out : L2)⟫_ℂ ≠ 0
    rw [inner_self_sph]; exact one_ne_zero
  let s : goodSet x₀ → Sph := fun q ↦ sec x₀ ⟨q.1.out, q.2⟩
  refine ⟨goodSet x₀, isOpen_goodSet x₀, hb, s, ?_, fun q ↦ ?_⟩
  · have hq := (isQuotientMap_quotient_mk' (s := MulAction.orbitRel Circle Sph)
      ).restrictPreimage_isOpen (isOpen_goodSet x₀)
    rw [hq.continuous_iff]
    refine Continuous.congr ((continuous_sec x₀).comp (continuous_subtype_val.subtype_mk
      fun y : ((fun y : Sph ↦ Quotient.mk (MulAction.orbitRel Circle Sph) y) ⁻¹'
        goodSet x₀) ↦ (inner_out_ne_iff x₀ y.1).1 y.2)) fun y ↦ ?_
    exact (sec_eq x₀ _ _ (Quotient.out_eq _)).symm
  · change Quotient.mk _ (sec x₀ ⟨q.1.out, q.2⟩) = q.1
    rw [mk_sec]; exact Quotient.out_eq _

/-- The universal principal `U(1)`-bundle `S(ℓ²) → P(ℓ²)`: the circle acts by scalars on the unit
sphere of `ℓ²(ℕ, ℂ)`, which is contractible; the base is metrisable, hence paracompact. -/
noncomputable def circleBundle : UniversalPrincipalBundle Circle where
  E := Sph
  free := free_circle
  isNumerable :=
    haveI := metrizableSpace_base
    haveI : ParacompactSpace (Quotient (MulAction.orbitRel Circle Sph)) :=
      letI := TopologicalSpace.metrizableSpaceMetric (Quotient (MulAction.orbitRel Circle Sph))
      inferInstance
    .of_paracompactSpace free_circle exists_localSection_circle
      ⟨transl, continuous_transl, transl_smul⟩

/-- A universal principal `G`-bundle with a global section has a contractible group: the section
makes `G` a retract of the contractible `EG`. -/
theorem contractibleSpace_group_of_section {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : UniversalPrincipalBundle G) (s : P.base → P.E)
    (hs : Continuous s) (hsec : ∀ b, P.proj (s b) = b) : ContractibleSpace G := by
  obtain ⟨τ, hτc, hτ⟩ := P.exists_translation
  have hsec' : ∀ b, Quotient.mk (MulAction.orbitRel G P.E) (s b) = b := hsec
  let e : P.E := (ContractibleSpace.hequiv_unit P.E).some.invFun ()
  let c : P.E := s (Quotient.mk _ e)
  let i : C(G, P.E) := ⟨fun g ↦ g⁻¹ • c, continuous_inv.smul continuous_const⟩
  let r : C(P.E, G) := ⟨fun y ↦ τ ⟨(y, s (Quotient.mk _ y)), (hsec' _).symm⟩,
    hτc.comp (Continuous.subtype_mk (continuous_id.prodMk
      (hs.comp continuous_quotient_mk')) _)⟩
  have hri : r.comp i = ContinuousMap.id G := by
    ext g
    change τ ⟨(g⁻¹ • c, s (Quotient.mk _ (g⁻¹ • c))), _⟩ = g
    have hmk : Quotient.mk (MulAction.orbitRel G P.E) (g⁻¹ • c) =
        Quotient.mk _ e :=
      (Quotient.sound (MulAction.mem_orbit c g⁻¹)).trans (hsec' _)
    have h1 := hτ ⟨(g⁻¹ • c, s (Quotient.mk _ (g⁻¹ • c))), (hsec' _).symm⟩
    simp only at h1
    obtain ⟨t, ht⟩ : ∃ t, τ ⟨(g⁻¹ • c, s (Quotient.mk _ (g⁻¹ • c))), (hsec' _).symm⟩ = t :=
      ⟨_, rfl⟩
    rw [ht] at h1 ⊢
    have h2 : s (Quotient.mk (MulAction.orbitRel G P.E) (g⁻¹ • c)) = c := by
      rw [hmk]
    rw [h2, smul_smul] at h1
    have := P.free _ c h1
    rw [mul_inv_eq_one] at this
    exact this
  rw [contractible_iff_id_nullhomotopic]
  rw [← hri]
  exact ((id_nullhomotopic P.E).comp_right r).comp_left i

/-- Separation: the universal `U(1)`-bundle `S(ℓ²) → P(ℓ²)` has no continuous global section.
A section would make `U(1)` a retract of the contractible sphere
(`contractibleSpace_group_of_section`), hence contractible, and `U(1)` is not simply
connected. The trivial group acting on a point has a global section. -/
theorem circleBundle_no_globalSection :
    ¬ ∃ s : circleBundle.base → circleBundle.E, Continuous s ∧
      ∀ b, circleBundle.proj (s b) = b := by
  rintro ⟨s, hs, hsec⟩
  have := contractibleSpace_group_of_section circleBundle s hs hsec
  exact not_simplyConnectedSpace_circle inferInstance

/-- Separation: the universal cover `ℝ → ℝ/ℤ` has no global section. A section would make the
discrete group `ℤ` a retract of the contractible `ℝ`, hence connected. -/
theorem realLineBundle_no_globalSection :
    ¬ ∃ s : realLineBundle.base → realLineBundle.E, Continuous s ∧
      ∀ b, realLineBundle.proj (s b) = b := by
  rintro ⟨s, hs, hsec⟩
  have := contractibleSpace_group_of_section realLineBundle s hs hsec
  have h := (isClopen_discrete ({1} : Set (Multiplicative ℤ))).eq_univ ⟨1, rfl⟩
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ ({1} : Set (Multiplicative ℤ)) := h ▸ Set.mem_univ _
  simp at h1

/-- Path lifting on `ℝ` for a universal bundle, up to stage `k` of a subdivision of `[0, 1]`. -/
theorem pathLift_aux {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : UniversalPrincipalBundle G) (γ : ℝ → Quotient (MulAction.orbitRel G P.E))
    (hγ : Continuous γ) (hγ0 : ∀ t ≤ 0, γ t = γ 0) (N : ℕ) (hN : 0 < N)
    (hloc : ∀ k < N, ∃ U : Set (Quotient (MulAction.orbitRel G P.E)),
      (∀ t, (k : ℝ) / N ≤ t → t ≤ ((k : ℝ) + 1) / N → γ t ∈ U) ∧
      ∃ s : U → P.E, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1) :
    ∀ k ≤ N, ∃ f : ℝ → P.E, Continuous f ∧
      ∀ t ≤ (k : ℝ) / N, Quotient.mk _ (f t) = γ t := by
  obtain ⟨τ, hτc, hτ⟩ := P.exists_translation
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ ↦ (γ 0).out, continuous_const, fun t ht ↦ ?_⟩
    rw [Quotient.out_eq, hγ0 t (by simpa using ht)]
  | succ k ih =>
    intro hk
    obtain ⟨f, hf, hfγ⟩ := ih (by omega)
    obtain ⟨U, hU, s, hs, hsec⟩ := hloc k (by omega)
    set a : ℝ := (k : ℝ) / N
    set b : ℝ := ((k : ℝ) + 1) / N
    have hab : a ≤ b := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    let c : ℝ → ℝ := fun t ↦ max a (min t b)
    have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
    have hcU : ∀ t, γ (c t) ∈ U := fun t ↦
      hU _ (le_max_left _ _) (max_le hab (min_le_right _ _))
    let σ : ℝ → P.E := fun t ↦ s ⟨γ (c t), hcU t⟩
    have hσ : Continuous σ := hs.comp ((hγ.comp hc).subtype_mk _)
    have hσa : Quotient.mk (MulAction.orbitRel G P.E) (σ a) = γ a := by
      change Quotient.mk _ (s ⟨γ (c a), hcU a⟩) = γ a
      rw [hsec]
      change γ (max a (min a b)) = γ a
      rw [min_eq_left hab, max_self]
    have hm : Quotient.mk (MulAction.orbitRel G P.E) (σ a) = Quotient.mk _ (f a) := by
      rw [hσa, hfγ a le_rfl]
    let g : G := τ ⟨(σ a, f a), hm⟩
    have hg : g • σ a = f a := hτ ⟨(σ a, f a), hm⟩
    refine ⟨fun t ↦ if t ≤ a then f t else g • σ t, ?_, fun t ht ↦ ?_⟩
    · exact Continuous.if_le hf (continuous_const.smul hσ) continuous_id continuous_const
        fun t ht ↦ by rw [ht, hg]
    · have ht' : t ≤ b := by simpa [b] using ht
      by_cases hta : t ≤ a
      · simp only [hta, if_true]; exact hfγ t hta
      · simp only [hta, if_false]
        rw [Quotient.sound (MulAction.mem_orbit (σ t) g)]
        change Quotient.mk _ (s ⟨γ (c t), hcU t⟩) = γ t
        rw [hsec]
        change γ (max a (min t b)) = γ t
        rw [min_eq_left ht', max_eq_right (le_of_not_ge hta)]

/-- Path lifting for a universal bundle: every path in `BG` lifts to `EG`. -/
theorem pathLift {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : UniversalPrincipalBundle G) (γ : C(unitInterval, P.base)) :
    ∃ γ' : C(unitInterval, P.E), ∀ t, P.proj (γ' t) = γ t := by
  classical
  let γr : ℝ → Quotient (MulAction.orbitRel G P.E) := fun t ↦ γ (Set.projIcc 0 1 zero_le_one t)
  have hγr : Continuous γr := γ.continuous.comp continuous_projIcc
  have hγ0 : ∀ t ≤ 0, γr t = γr 0 := fun t ht ↦ by
    simp only [γr, Set.projIcc_of_le_left _ ht, Set.projIcc_left]
  choose U hUo hbU s hs hsec using P.exists_localSection
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)) (c := fun b ↦ γr ⁻¹' U b)
    (fun b ↦ (hUo b).preimage hγr) (fun t _ ↦ Set.mem_iUnion.2 ⟨γr t, hbU _⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1N : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hδ).1 hN
    linarith
  have hloc : ∀ k < N, ∃ U' : Set (Quotient (MulAction.orbitRel G P.E)),
      (∀ t, (k : ℝ) / N ≤ t → t ≤ ((k : ℝ) + 1) / N → γr t ∈ U') ∧
      ∃ s' : U' → P.E, Continuous s' ∧ ∀ y, Quotient.mk _ (s' y) = y.1 := by
    intro k hk
    have hkmem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk.le) hNr.le⟩
    obtain ⟨b, hb⟩ := hball _ hkmem
    refine ⟨U b, fun t h1 h2 ↦ hb ?_, s b, hs b, hsec b⟩
    have hd : ((k : ℝ) + 1) / N - k / N = 1 / N := by field_simp; ring
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨f, hf, hfγ⟩ := pathLift_aux P γr hγr hγ0 N hN0 hloc N le_rfl
  refine ⟨⟨fun t ↦ f t, hf.comp continuous_subtype_val⟩, fun t ↦ ?_⟩
  have := hfγ t (by rw [div_self hNr.ne']; exact t.2.2)
  change Quotient.mk _ (f t) = γ t
  rw [this]
  simp only [γr, Set.projIcc_val]

/-- Path lifting for `circleBundle`: every path in `P(ℓ²)` lifts to the sphere `S(ℓ²)`. -/
theorem circleBundle_pathLift (γ : C(unitInterval, circleBundle.base)) :
    ∃ γ' : C(unitInterval, circleBundle.E), ∀ t, circleBundle.proj (γ' t) = γ t :=
  pathLift circleBundle γ

/-- May's `π₁(BG) ≅ π₀(G)` for a path-connected group: the base of a universal bundle is simply
connected. A loop lifts to a path in `EG`, which a path in `G` closes up; the closed loop is
null-homotopic in the contractible `EG`, and it projects back to the loop. -/
theorem simplyConnected_base {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PathConnectedSpace G] (P : UniversalPrincipalBundle G) : SimplyConnectedSpace P.base := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstanceAs (PathConnectedSpace (Quotient (MulAction.orbitRel G P.E))),
    fun x γ ↦ ?_⟩
  obtain ⟨γ', hγ'⟩ := pathLift P γ.toContinuousMap
  have hγ't : ∀ t, Quotient.mk (MulAction.orbitRel G P.E) (γ' t) = γ t := hγ'
  have h01 : Quotient.mk (MulAction.orbitRel G P.E) (γ' 0) = Quotient.mk _ (γ' 1) := by
    rw [hγ't, hγ't, γ.source, γ.target]
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h01))
  let h : Path (1 : G) g := PathConnectedSpace.somePath 1 g
  let L : Path (γ' 0) (γ' 0) :=
    { toFun := fun t ↦ h t • γ' t
      continuous_toFun := h.continuous.smul γ'.continuous
      source' := by simp
      target' := by simp [hg] }
  have hL : L.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  have hx : Quotient.mk (MulAction.orbitRel G P.E) (γ' 0) = x := by rw [hγ't, γ.source]
  subst hx
  have e1 : γ = L.map (f := Quotient.mk (MulAction.orbitRel G P.E)) continuous_quotient_mk' := by
    refine Path.ext (funext fun t ↦ ?_)
    change γ t = Quotient.mk _ (h t • γ' t)
    exact (hγ't t).symm.trans (Quotient.sound (MulAction.mem_orbit (γ' t) (h t))).symm
  rw [e1]
  exact hL.map ⟨_, continuous_quotient_mk'⟩

/-- May's `π₁(BG) ≅ π₀(G)` at `G = U(1)`: the base `P(ℓ²)` is simply connected. It follows from
`circleBundle_pathLift`, the contractibility of the sphere and the connectedness of `U(1)`. -/
theorem circleBundle_simplyConnected_base : SimplyConnectedSpace circleBundle.base :=
  simplyConnected_base circleBundle

end UniversalPrincipalBundleTerms

/-!
### A locally trivial contractible free space that is not numerable

`ℝ` acts on the space `E` of triples `(x, a, b)` with `a, b ≥ 0` not both `0` and
`a b = min(x, 0)²` by `(x, a, b) ↦ (x, eᵗ a, e⁻ᵗ b)`. The space is homeomorphic to the plane
without a closed ray, so it is contractible and Hausdorff; the orbit space is a line branched at
`0`, whose two branch points no continuous function separates.
-/

namespace UniversalPrincipalBundleTerms.Branched

open Filter Topology Real

/-- The total space: triples `(x, a, b)` with `a, b ≥ 0` not both zero and `a b = min(x, 0)²`. -/
abbrev Tot : Type :=
  {p : ℝ × ℝ × ℝ // 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 * p.2.2 = min p.1 0 ^ 2 ∧ 0 < p.2.1 + p.2.2}

/-- The flow `(x, a, b) ↦ (x, eᵗ a, e⁻ᵗ b)`. -/
@[instance_reducible]
noncomputable def action : MulAction (Multiplicative ℝ) Tot where
  smul g p := ⟨(p.1.1, exp g.toAdd * p.1.2.1, exp (-g.toAdd) * p.1.2.2),
    mul_nonneg (exp_pos _).le p.2.1, mul_nonneg (exp_pos _).le p.2.2.1, by
      rw [exp_neg, mul_mul_mul_comm, mul_inv_cancel₀ (exp_pos _).ne', one_mul]
      exact p.2.2.2.1, by
      rcases p.2.1.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (exp_pos _) h)
          (mul_nonneg (exp_pos _).le p.2.2.1)
      · have hb : 0 < p.1.2.2 := by linarith [p.2.2.2.2]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (exp_pos _).le p.2.1)
          (mul_pos (exp_pos _) hb)⟩
  one_smul p := by
    apply Subtype.ext
    change (p.1.1, exp (0 : ℝ) * p.1.2.1, exp (-(0 : ℝ)) * p.1.2.2) = p.1
    simp
  mul_smul g h p := by
    apply Subtype.ext
    change (p.1.1, exp (g.toAdd + h.toAdd) * p.1.2.1, exp (-(g.toAdd + h.toAdd)) * p.1.2.2) =
      (p.1.1, exp g.toAdd * (exp h.toAdd * p.1.2.1),
        exp (-g.toAdd) * (exp (-h.toAdd) * p.1.2.2))
    rw [neg_add, exp_add, exp_add, mul_assoc, mul_assoc]

attribute [local instance] action

/-- The flow is continuous. -/
theorem continuousSMul : ContinuousSMul (Multiplicative ℝ) Tot :=
  ⟨by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩

attribute [local instance] continuousSMul

/-- The homeomorphism with the plane without the closed ray `x ≥ 0`, `y = 0`. -/
noncomputable def planeHomeo : Tot ≃ₜ {q : ℝ × ℝ | q.1 < 0 ∨ q.2 ≠ 0} where
  toFun p := ⟨(p.1.1, (p.1.2.1 - p.1.2.2) / 2), by
    by_cases h : p.1.1 < 0
    · exact Or.inl h
    · refine Or.inr fun h' => ?_
      have hm : p.1.2.1 * p.1.2.2 = 0 := by
        rw [p.2.2.2.1, min_eq_right (not_lt.1 h)]; norm_num
      have e : p.1.2.1 = p.1.2.2 := by linarith [show (p.1.2.1 - p.1.2.2) / 2 = 0 from h']
      rw [e, mul_self_eq_zero] at hm
      linarith [p.2.2.2.2]⟩
  invFun q := ⟨(q.1.1, √(min q.1.1 0 ^ 2 + q.1.2 ^ 2) + q.1.2,
      √(min q.1.1 0 ^ 2 + q.1.2 ^ 2) - q.1.2), by
    have hs : 0 ≤ min q.1.1 0 ^ 2 + q.1.2 ^ 2 := by positivity
    have hab : |q.1.2| ≤ √(min q.1.1 0 ^ 2 + q.1.2 ^ 2) :=
      abs_le_sqrt (by linarith [sq_nonneg (min q.1.1 0)])
    refine ⟨by linarith [(abs_le.1 hab).1], by linarith [(abs_le.1 hab).2], ?_, ?_⟩
    · dsimp only
      nlinarith [sq_sqrt hs]
    · have : 0 < √(min q.1.1 0 ^ 2 + q.1.2 ^ 2) := sqrt_pos.2 <| by
        rcases q.2 with h | h
        · rw [min_eq_left h.le]
          have := sq_pos_of_neg h
          positivity
        · positivity
      linarith⟩
  left_inv p := by
    have e : √(min p.1.1 0 ^ 2 + ((p.1.2.1 - p.1.2.2) / 2) ^ 2) =
        (p.1.2.1 + p.1.2.2) / 2 := by
      rw [sqrt_eq_iff_mul_self_eq (by positivity) (by linarith [p.2.2.2.2]), ← p.2.2.2.1]
      ring
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [e] <;> ring
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    dsimp only
    ring
  continuous_toFun := by refine Continuous.subtype_mk ?_ _; fun_prop
  continuous_invFun := by refine Continuous.subtype_mk ?_ _; fun_prop

/-- The total space is contractible: the plane without the ray is star-shaped about `(-1, 0)`. -/
theorem contractibleSpace : ContractibleSpace Tot := by
  have hs : StarConvex ℝ ((-1 : ℝ), (0 : ℝ)) {q : ℝ × ℝ | q.1 < 0 ∨ q.2 ≠ 0} := by
    intro q hq a b ha hb hab
    rcases eq_or_lt_of_le hb with rfl | hb'
    · left
      simp [(by linarith : a = 1)]
    · rcases hq with h | h
      · left
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        nlinarith
      · right
        simp [hb'.ne', h]
  haveI := hs.contractibleSpace ⟨(-1, 0), Or.inl (by norm_num)⟩
  exact planeHomeo.contractibleSpace

attribute [local instance] contractibleSpace

/-- The orbit map. -/
noncomputable def orb : Tot → Quotient (MulAction.orbitRel (Multiplicative ℝ) Tot) :=
  Quotient.mk _

/-- An orbit is fixed by `x` and by whether `a` and whether `b` vanish. -/
theorem orb_eq_iff {p q : Tot} : orb p = orb q ↔
    p.1.1 = q.1.1 ∧ (0 < p.1.2.1 ↔ 0 < q.1.2.1) ∧ (0 < p.1.2.2 ↔ 0 < q.1.2.2) := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
    exact ⟨rfl, mul_pos_iff_of_pos_left (exp_pos _), mul_pos_iff_of_pos_left (exp_pos _)⟩
  · rintro ⟨hx, ha, hb⟩
    refine Quotient.sound (MulAction.orbitRel_apply.2 ?_)
    rcases q.2.1.lt_or_eq with h | h
    · refine ⟨Multiplicative.ofAdd (log (p.1.2.1 / q.1.2.1)), Subtype.ext ?_⟩
      have hp := ha.2 h
      refine Prod.ext hx.symm (Prod.ext ?_ ?_)
      · change exp (log (p.1.2.1 / q.1.2.1)) * q.1.2.1 = _
        rw [exp_log (by positivity), div_mul_cancel₀ _ h.ne']
      · change exp (-log (p.1.2.1 / q.1.2.1)) * q.1.2.2 = _
        rw [exp_neg, exp_log (by positivity), inv_div]
        field_simp
        rw [q.2.2.2.1, ← hx, ← p.2.2.2.1]
    · have hq : 0 < q.1.2.2 := by linarith [q.2.2.2.2]
      have hp := hb.2 hq
      have hp0 : p.1.2.1 = 0 := le_antisymm (not_lt.1 fun hc => (ha.1 hc).ne h) p.2.1
      refine ⟨Multiplicative.ofAdd (-log (p.1.2.2 / q.1.2.2)), Subtype.ext ?_⟩
      refine Prod.ext hx.symm (Prod.ext ?_ ?_)
      · change _ * q.1.2.1 = _
        rw [← h, hp0, mul_zero]
      · change exp (- -log (p.1.2.2 / q.1.2.2)) * q.1.2.2 = _
        rw [neg_neg, exp_log (by positivity), div_mul_cancel₀ _ hq.ne']

/-- The section `x ↦ (x, 1, min(x, 0)²)` through the orbits with `a > 0`. -/
noncomputable def upper (x : ℝ) : Tot := ⟨(x, 1, min x 0 ^ 2), zero_le_one, sq_nonneg _, one_mul _,
  add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)⟩

/-- The section `x ↦ (x, min(x, 0)², 1)` through the orbits with `b > 0`. -/
noncomputable def lower (x : ℝ) : Tot := ⟨(x, min x 0 ^ 2, 1), sq_nonneg _, zero_le_one, mul_one _,
  add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos⟩

/-- The section through the orbits with `a > 0` is continuous. -/
theorem continuous_upper : Continuous upper := Continuous.subtype_mk (by fun_prop) _

/-- The section through the orbits with `b > 0` is continuous. -/
theorem continuous_lower : Continuous lower := Continuous.subtype_mk (by fun_prop) _

/-- The branched line: the orbit space of the flow. -/
abbrev Base : Type := Quotient (MulAction.orbitRel (Multiplicative ℝ) Tot)

/-- The flow is free. -/
theorem free (g : Multiplicative ℝ) (p : Tot) (h : g • p = p) : g = 1 := by
  have e := congrArg (fun q : Tot => q.1) h
  have e1 : exp g.toAdd * p.1.2.1 = p.1.2.1 := congrArg (fun q => q.2.1) e
  have e2 : exp (-g.toAdd) * p.1.2.2 = p.1.2.2 := congrArg (fun q => q.2.2) e
  refine Multiplicative.toAdd.injective ?_
  rcases p.2.1.lt_or_eq with h | h
  · exact exp_eq_one_iff _ |>.1 (mul_eq_right₀ h.ne' |>.1 e1)
  · have hb : 0 < p.1.2.2 := by linarith [p.2.2.2.2]
    exact neg_eq_zero.1 (exp_eq_one_iff _ |>.1 (mul_eq_right₀ hb.ne' |>.1 e2))

/-- The orbit map has local sections. -/
theorem exists_localSection (b : Base) : ∃ U : Set Base, IsOpen U ∧ b ∈ U ∧
    ∃ s : U → Tot, Continuous s ∧ ∀ y, orb (s y) = y.1 := by
  induction b using Quotient.inductionOn with
  | h p =>
    have hx : Continuous (Quotient.lift (fun q : Tot => q.1.1)
        fun a b h => (orb_eq_iff.1 (Quotient.sound h)).1) :=
      Continuous.quotient_lift (by fun_prop) _
    have hpre (f : Tot → ℝ) (hf : Continuous f)
        (hi : ∀ a b, orb a = orb b → (0 < f a ↔ 0 < f b)) :
        IsOpen (orb '' {q | 0 < f q}) := by
      refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
      have : orb ⁻¹' (orb '' {q | 0 < f q}) = {q | 0 < f q} :=
        Set.ext fun q => ⟨fun ⟨r, hr, e⟩ => (hi r q e).1 hr, fun h => ⟨q, h, rfl⟩⟩
      exact (congrArg IsOpen this).mpr (isOpen_lt continuous_const hf)
    rcases p.2.1.lt_or_eq with h | h
    · refine ⟨orb '' {q | 0 < q.1.2.1}, hpre _ (by fun_prop) fun a b e => (orb_eq_iff.1 e).2.1,
        ⟨p, h, rfl⟩, fun y => upper (Quotient.lift (fun q : Tot => q.1.1)
          (fun a b h => (orb_eq_iff.1 (Quotient.sound h)).1) y.1),
        continuous_upper.comp (hx.comp continuous_subtype_val), fun y => ?_⟩
      obtain ⟨_, q, hq, rfl⟩ := y
      refine orb_eq_iff.2 ⟨rfl, iff_of_true one_pos hq, ?_⟩
      have e := q.2.2.2.1
      show 0 < min q.1.1 0 ^ 2 ↔ _
      rw [← e, mul_pos_iff_of_pos_left hq]
    · have hb : 0 < p.1.2.2 := by linarith [p.2.2.2.2]
      refine ⟨orb '' {q | 0 < q.1.2.2}, hpre _ (by fun_prop) fun a b e => (orb_eq_iff.1 e).2.2,
        ⟨p, hb, rfl⟩, fun y => lower (Quotient.lift (fun q : Tot => q.1.1)
          (fun a b h => (orb_eq_iff.1 (Quotient.sound h)).1) y.1),
        continuous_lower.comp (hx.comp continuous_subtype_val), fun y => ?_⟩
      obtain ⟨_, q, hq, rfl⟩ := y
      refine orb_eq_iff.2 ⟨rfl, ?_, iff_of_true one_pos hq⟩
      have e := q.2.2.2.1
      show 0 < min q.1.1 0 ^ 2 ↔ _
      rw [← e, mul_pos_iff_of_pos_right hq]

/-- The flow has a continuous translation function. -/
theorem exists_translation : ∃ τ : {p : Tot × Tot //
    Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) Tot) p.1 = Quotient.mk _ p.2} →
      Multiplicative ℝ, Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2 := by
  classical
  have hrel (r : {p : Tot × Tot // Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) Tot) p.1 =
      Quotient.mk _ p.2}) : ∃ g : Multiplicative ℝ, g • r.1.1 = r.1.2 :=
    MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact r.2.symm))
  choose τ hτ using hrel
  refine ⟨τ, continuous_iff_continuousAt.2 fun r => ?_, hτ⟩
  rcases r.1.1.2.1.lt_or_eq with h | h
  · have hev : (fun s => Multiplicative.ofAdd (log (s.1.2.1.2.1 / s.1.1.1.2.1))) =ᶠ[𝓝 r] τ := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous fun s : {p : Tot × Tot // _} => s.1.1.1.2.1)).mem_nhds h] with s hs
      rw [← hτ s]
      change Multiplicative.ofAdd (log (exp (τ s).toAdd * s.1.1.1.2.1 / s.1.1.1.2.1)) = _
      rw [mul_div_cancel_right₀ _ (ne_of_gt hs), log_exp]
      rfl
    refine ContinuousAt.congr ?_ hev
    refine continuous_ofAdd.continuousAt.comp ?_
    refine ContinuousAt.log (ContinuousAt.div (Continuous.continuousAt (by fun_prop))
      (Continuous.continuousAt (by fun_prop)) h.ne') ?_
    exact div_ne_zero (by rw [← hτ r]; exact (mul_pos (exp_pos _) h).ne') h.ne'
  · have hb : 0 < r.1.1.1.2.2 := by linarith [r.1.1.2.2.2.2]
    have hev : (fun s => Multiplicative.ofAdd (-log (s.1.2.1.2.2 / s.1.1.1.2.2))) =ᶠ[𝓝 r] τ := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous fun s : {p : Tot × Tot // _} => s.1.1.1.2.2)).mem_nhds hb] with s hs
      rw [← hτ s]
      change Multiplicative.ofAdd (-log (exp (-(τ s).toAdd) * s.1.1.1.2.2 / s.1.1.1.2.2)) = _
      rw [mul_div_cancel_right₀ _ (ne_of_gt hs), log_exp, neg_neg]
      rfl
    refine ContinuousAt.congr ?_ hev
    refine continuous_ofAdd.continuousAt.comp ?_
    refine ContinuousAt.neg (ContinuousAt.log (ContinuousAt.div
      (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop)) hb.ne') ?_)
    exact div_ne_zero (by rw [← hτ r]; exact (mul_pos (exp_pos _) hb).ne') hb.ne'

/-- Every point of the branched line lies in the base set of an equivariant trivialisation: the
flow is free, locally trivial and has contractible total space. -/
theorem exists_trivialization (b : Base) :
    ∃ e : Trivialization (Multiplicative ℝ)
      (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) Tot)), b ∈ e.baseSet ∧
        ∀ x ∈ e.source, ∀ g : Multiplicative ℝ, (e (g⁻¹ • x)).2 = (e x).2 * g := by
  obtain ⟨U, hU, hb, s, hs, hsec⟩ := exists_localSection b
  exact UniversalPrincipalBundle.exists_trivialization_of_localSection free exists_translation b U
    hU hb s hs hsec

/-- Freeness, local triviality and contractibility do not make a universal bundle: the flow over
the branched line is not numerable. Its two
branch points lie in the support of the same member of any partition of unity, and a
trivialization over both would make their neighbourhoods in the Hausdorff total space meet. -/
theorem not_isNumerable : ¬ UniversalPrincipalBundle.IsNumerable (Multiplicative ℝ) Tot := by
  rintro ⟨ρ, hρ⟩
  have hne : orb (upper 0) ≠ orb (lower 0) := fun h => by
    simpa [upper, lower] using (orb_eq_iff.1 h).2.1
  let u : ℝ → Base := fun t => orb (upper (-|t|))
  let l : ℝ → Base := fun t => orb (lower (-|t|))
  have hu : Continuous u :=
    continuous_quotient_mk'.comp (continuous_upper.comp continuous_abs.neg)
  have hl : Continuous l :=
    continuous_quotient_mk'.comp (continuous_lower.comp continuous_abs.neg)
  have hul : ∀ t ∈ ({0}ᶜ : Set ℝ), u t = l t := fun t ht => by
    have hm : 0 < min (-|t|) (0 : ℝ) ^ 2 := by
      rw [min_eq_left (neg_nonpos.2 (abs_nonneg t))]
      exact sq_pos_of_neg (neg_lt_zero.2 (abs_pos.2 ht))
    exact orb_eq_iff.2 ⟨rfl, iff_of_true one_pos hm, iff_of_true hm one_pos⟩
  obtain ⟨e, he⟩ := ρ.exists_pos (Set.mem_univ (u 0))
  have hl0 : ρ e (u 0) = ρ e (l 0) := congrFun
    (((ρ e).continuous.comp hu).ext_on (dense_compl_singleton 0) ((ρ e).continuous.comp hl)
      fun t ht => congrArg (ρ e) (hul t ht)) 0
  have hU : u 0 ∈ e.1.baseSet := hρ e (subset_tsupport _ he.ne')
  have hL : l 0 ∈ e.1.baseSet := hρ e (subset_tsupport _ (ne_of_eq_of_ne hl0.symm he.ne'))
  let g : Multiplicative ℝ := 1
  let Y : Base → Tot := fun b => e.1.toOpenPartialHomeomorph.symm (b, g)
  have hY : ∀ b ∈ e.1.baseSet, orb (Y b) = b := fun b hb => e.1.proj_symm_apply' hb
  have hc : ∀ c : ℝ → Base, Continuous c → c 0 ∈ e.1.baseSet →
      Tendsto (fun t => Y (c t)) (𝓝[≠] 0) (𝓝 (Y (c 0))) := fun c hc h0 =>
    ((e.1.toOpenPartialHomeomorph.continuousAt_symm (e.1.mem_target.2 h0)).comp
      (f := fun t => (c t, g)) (hc.prodMk continuous_const).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
  have hlim : Y (u 0) = Y (l 0) := tendsto_nhds_unique
    ((hc u hu hU).congr' (eventually_nhdsWithin_of_forall fun t ht => congrArg Y (hul t ht)))
    (hc l hl hL)
  apply hne
  have := congrArg orb hlim
  rw [hY _ hU, hY _ hL] at this
  simpa [u, l] using this

/-- The branched bundle is trivial over each set of a cover of its base by two open sets: such a
cover does not make a bundle numerable. -/
theorem exists_two_localSections : ∃ U : Bool → Set Base,
    (∀ i, IsOpen (U i)) ∧ (∀ b, ∃ i, b ∈ U i) ∧
      ∀ i, ∃ s : U i → Tot, Continuous s ∧ ∀ y, orb (s y) = y.1 := by
  have hx : Continuous (fun b : Base => Quotient.lift (fun q : Tot => q.1.1)
      (fun a c h => (orb_eq_iff.1 (Quotient.sound h)).1) b) :=
    Continuous.quotient_lift (by fun_prop) _
  let A : Bool → Set Tot := fun i => if i then {q | 0 < q.1.2.1} else {q | 0 < q.1.2.2}
  refine ⟨fun i => orb '' A i, fun i => ?_, fun b => ?_, fun i => ?_⟩
  · refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
    have : orb ⁻¹' (orb '' A i) = A i := Set.ext fun q => ⟨fun ⟨r, hr, e⟩ => by
      cases i
      · exact (orb_eq_iff.1 e).2.2.1 hr
      · exact (orb_eq_iff.1 e).2.1.1 hr, fun h => ⟨q, h, rfl⟩⟩
    refine (congrArg IsOpen this).mpr ?_
    cases i <;> exact isOpen_lt continuous_const (by fun_prop)
  · induction b using Quotient.inductionOn with
    | h p =>
      rcases p.2.1.lt_or_eq with h | h
      · exact ⟨true, p, h, rfl⟩
      · exact ⟨false, p, (by linarith [p.2.2.2.2] : 0 < p.1.2.2), rfl⟩
  · let x : (orb '' A i) → ℝ := fun y => Quotient.lift (fun q : Tot => q.1.1)
      (fun a c h => (orb_eq_iff.1 (Quotient.sound h)).1) y.1
    refine ⟨fun y => cond i (upper (x y)) (lower (x y)), ?_, fun y => ?_⟩
    · cases i
      · exact continuous_lower.comp (hx.comp continuous_subtype_val)
      · exact continuous_upper.comp (hx.comp continuous_subtype_val)
    · obtain ⟨_, q, hq, rfl⟩ := y
      have e := q.2.2.2.1
      cases i
      · refine orb_eq_iff.2 ⟨rfl, ?_, iff_of_true one_pos hq⟩
        show 0 < min q.1.1 0 ^ 2 ↔ _
        rw [← e, mul_pos_iff_of_pos_right hq]
      · refine orb_eq_iff.2 ⟨rfl, iff_of_true one_pos hq, ?_⟩
        show 0 < min q.1.1 0 ^ 2 ↔ _
        rw [← e, mul_pos_iff_of_pos_left hq]

end UniversalPrincipalBundleTerms.Branched

end
