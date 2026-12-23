/-
Tests for principal bundles as objects, with the group acting on the right.
-/
import Canon.Topology.FiberBundle.Principal
import Canon.Topology.FiberBundle.Numerable
import Canon.Topology.FiberBundle.RightPrincipal
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Lemmas.Topology.PrincipalBundle
import Mathlib.Tactic.Linarith
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Separation.Regular

/-!
# Tests for principal bundles as objects

Agreement of `PrincipalBundle` with `IsPrincipalBundle`, the same notion as a property of a map
for the left action `g • p = p · g⁻¹`.  Properties: the action is free, the fibres are the
orbits, the projection is an open quotient map, and two local trivialisations that carry the
action to right multiplication differ by left translations of the group, through a continuous
map from the overlap of their base sets to the group; the multiplication of the group is
continuous if there is a bundle over a nonempty base.  Examples: the product `B × G`, the real
line over the circle `ℝ / ℤ`, and every surjective covering with a discrete group acting simply
transitively on its fibres.  Non-examples: a trivial action of a nontrivial group, an injective
projection, and the real line over the circle with the integers acting by even translations.

For `PrincipalBundle.IsNumerable`: a bundle with a local trivialisation over the whole base is
numerable, every bundle over a paracompact Hausdorff base is numerable, and a numerable bundle
over a base on which every continuous real function is constant has a local trivialisation
over the whole base; numerability is the existence of a numerable trivialising cover.  The real
line over the circle is numerable and not trivial, and the nontrivial double cover of the
four-point circle is not numerable.
-/

namespace PrincipalBundleObjectSanity

open Bundle MulOpposite Set

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]

/-! ### Agreement with `IsPrincipalBundle` -/

/-- The projection of a principal bundle is a principal bundle in the sense of
`IsPrincipalBundle`, for the left action `g • p = p · g⁻¹` of the group on the total space. -/
theorem isPrincipalBundle_proj (P : PrincipalBundle.{u} G B) :
    @IsPrincipalBundle G _ _ P.E B _ _
      (MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom) P.proj := by
  intro b
  obtain ⟨e, hb, he⟩ := P.exists_trivialization b
  refine ⟨e, hb, fun p hp g => ?_⟩
  have hmem : op g⁻¹ • p ∈ e.source := by
    rw [e.mem_source, P.proj_smul]
    exact e.mem_source.mp hp
  refine ⟨hmem, Prod.ext ?_ (he p hp g⁻¹)⟩
  change (e (op g⁻¹ • p)).1 = (e p).1
  rw [e.coe_fst hmem, P.proj_smul, e.coe_fst hp]

/-- A principal bundle in the sense of `IsPrincipalBundle`, for a topological group acting on
the left, is the projection of a `PrincipalBundle` with the same total space, on which `g` acts
on the right by `p · g = g⁻¹ • p`. -/
theorem exists_of_isPrincipalBundle [IsTopologicalGroup G] {E : Type u} [TopologicalSpace E]
    [MulAction G E] {f : E → B} (h : IsPrincipalBundle G f) :
    ∃ P : PrincipalBundle.{u} G B, ∃ e : P.E ≃ₜ E,
      (∀ x, f (e x) = P.proj x) ∧ ∀ (g : G) (x : P.E), e (op g • x) = g⁻¹ • e x := by
  have hc : ContinuousSMul G E := h.continuousSMul
  let _ : MulAction Gᵐᵒᵖ E := MulAction.compHom E (MulEquiv.inv' G).symm.toMonoidHom
  have hsmul : ∀ (a : Gᵐᵒᵖ) (x : E), a • x = (unop a)⁻¹ • x := fun _ _ => rfl
  have : ContinuousSMul Gᵐᵒᵖ E :=
    ⟨((continuous_unop.comp continuous_fst).inv.smul continuous_snd).congr
      fun x => (hsmul x.1 x.2).symm⟩
  refine ⟨{ E := E
            proj := f
            proj_smul := fun a x => by rw [hsmul, h.map_smul]
            exists_trivialization := fun b => ?_ }, Homeomorph.refl E, fun _ => rfl,
    fun g x => hsmul (op g) x⟩
  obtain ⟨e, hb, he⟩ := h b
  refine ⟨e, hb, fun p hp g => ?_⟩
  rw [hsmul, unop_op, (he p hp g⁻¹).2, inv_inv]

/-- The projection of a principal bundle is a principal bundle in the sense of
`IsRightPrincipalBundle`. -/
theorem isRightPrincipalBundle_proj (P : PrincipalBundle.{u} G B) :
    IsRightPrincipalBundle G P.proj := by
  intro b
  obtain ⟨e, hb, he⟩ := P.exists_trivialization b
  refine ⟨e, hb, fun p hp g => ?_⟩
  have hmem : op g • p ∈ e.source := e.mem_source.mpr (by
    rw [P.proj_smul]
    exact e.mem_source.mp hp)
  exact ⟨hmem, Prod.ext (by rw [e.coe_fst hmem, P.proj_smul, e.coe_fst hp]) (he p hp g)⟩

/-- For a topological group a map that is a principal bundle in the sense of
`IsRightPrincipalBundle` is the projection of a `PrincipalBundle` with the same action, which is
automatically continuous: the bundles of this file are exactly the principal bundles of a
topological group. -/
theorem exists_of_isRightPrincipalBundle [IsTopologicalGroup G] {E : Type u} [TopologicalSpace E]
    [MulAction Gᵐᵒᵖ E] {f : E → B} (h : IsRightPrincipalBundle G f) :
    ∃ P : PrincipalBundle.{u} G B, ∃ e : P.E ≃ₜ E,
      (∀ x, f (e x) = P.proj x) ∧ ∀ (g : G) (x : P.E), e (op g • x) = op g • e x := by
  let act : MulAction G E := MulAction.compHom E (MulEquiv.inv' G).toMonoidHom
  have h' : @IsPrincipalBundle G _ _ E B _ _ act f := fun b => by
    obtain ⟨e, hb, he⟩ := h b
    exact ⟨e, hb, fun p hp g => he p hp g⁻¹⟩
  obtain ⟨P, e, hf, hsmul⟩ := @exists_of_isPrincipalBundle G _ _ B _ _ E _ act f h'
  refine ⟨P, e, hf, fun g x => ?_⟩
  rw [hsmul]
  change op (g⁻¹)⁻¹ • e x = _
  rw [inv_inv]

/-! ### Properties -/

/-- The group acts freely on the total space of a principal bundle. -/
theorem eq_one_of_smul_eq (P : PrincipalBundle.{u} G B) {g : G} {p : P.E}
    (h : op g • p = p) : g = 1 :=
  P.eq_one_of_smul_eq h

/-- The fibres of the projection of a principal bundle are the orbits of the group: the group
acts transitively on each fibre and preserves it. -/
theorem proj_eq_iff (P : PrincipalBundle.{u} G B) {p q : P.E} :
    P.proj p = P.proj q ↔ ∃ g : G, op g • p = q :=
  P.proj_eq_iff

/-- The projection of a principal bundle is an open quotient map, so the base is the space of
orbits of the total space. -/
theorem isOpenQuotientMap_proj (P : PrincipalBundle.{u} G B) : IsOpenQuotientMap P.proj :=
  P.isOpenQuotientMap_proj

/-- The structure group of a principal bundle is the group acting on itself by left
translations: two local trivialisations `e`, `e'` that carry the action to right multiplication
differ over the overlap of their base sets by `(b, g) ↦ (b, k b * g)`, for a map `k` from the
base to the group that is continuous on the overlap. -/
theorem exists_transition_eq_mul (P : PrincipalBundle.{u} G B) {e e' : Trivialization G P.proj}
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g)
    (he' : ∀ p ∈ e'.source, ∀ g : G, (e' (op g • p)).2 = (e' p).2 * g) :
    ∃ k : B → G, ContinuousOn k (e.baseSet ∩ e'.baseSet) ∧
      ∀ b ∈ e.baseSet ∩ e'.baseSet, ∀ g : G,
        e' (e.toOpenPartialHomeomorph.symm (b, g)) = (b, k b * g) := by
  have hmaps : MapsTo (fun b => e.toOpenPartialHomeomorph.symm (b, 1))
      (e.baseSet ∩ e'.baseSet) e'.source := fun b hb => by
    rw [e'.mem_source, e.proj_symm_apply' hb.1]
    exact hb.2
  refine ⟨fun b => (e' (e.toOpenPartialHomeomorph.symm (b, 1))).2, ?_, fun b hb g => ?_⟩
  · exact continuous_snd.comp_continuousOn (e'.toOpenPartialHomeomorph.continuousOn.comp
      (e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun b hb => e.mem_target.mpr hb.1) hmaps)
  · have h0 : P.proj (e.toOpenPartialHomeomorph.symm (b, 1)) = b := e.proj_symm_apply' hb.1
    have hs : op g • e.toOpenPartialHomeomorph.symm (b, 1) ∈ e'.source :=
      e'.mem_source.mpr (by rw [P.proj_smul, h0]; exact hb.2)
    rw [P.symm_mk_eq_smul he hb.1 g]
    refine Prod.ext ?_ ?_
    · rw [e'.coe_fst hs, P.proj_smul, h0]
    · exact he' _ (hmaps hb) g

/-- A group with a topology has a principal bundle over a nonempty base only if its
multiplication is continuous: over a point of the base the action is the multiplication of the
group. -/
theorem continuousMul_of_nonempty [Nonempty B] (P : PrincipalBundle.{u} G B) : ContinuousMul G := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (Classical.arbitrary B)
  have hmem (g : G) : (Classical.arbitrary B, g) ∈ e.target := e.mem_target.2 hb
  have hs : Continuous fun g : G => e.toOpenPartialHomeomorph.symm (Classical.arbitrary B, g) :=
    e.continuousOn_invFun.comp_continuous (by fun_prop) hmem
  have hsrc (g : G) : e.toOpenPartialHomeomorph.symm (Classical.arbitrary B, g) ∈ e.source :=
    e.map_target (hmem g)
  refine ⟨(continuous_snd.comp (e.continuousOn_toFun.comp_continuous
    ((continuous_op.comp continuous_snd).smul (hs.comp continuous_fst)) fun x => ?_)).congr
      fun x => ?_⟩
  · exact e.mem_source.2 ((P.proj_smul _ _).symm ▸ e.mem_source.1 (hsrc x.1))
  · exact (he _ (hsrc x.1) x.2).trans (by rw [e.apply_symm_apply (hmem x.1)])

/-! ### Examples -/

/-- The product `B × G` with the first projection, the group acting by right multiplication on
the second factor, is a principal bundle: the trivial bundle. -/
theorem exists_trivial (B G : Type u) [TopologicalSpace B] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∃ P : PrincipalBundle.{u} G B, ∃ e : P.E ≃ₜ B × G,
      (∀ x, (e x).1 = P.proj x) ∧ ∀ (g : G) (x : P.E), e (op g • x) = ((e x).1, (e x).2 * g) :=
  ⟨PrincipalBundle.trivial B G, Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩

/-- The real line over the circle `ℝ / ℤ`, the integers acting by the translations
`t · n = t + n`, is a principal bundle for the discrete group of the integers. -/
theorem exists_realLine :
    ∃ P : PrincipalBundle.{0} (Multiplicative ℤ) UnitAddCircle, ∃ e : P.E ≃ₜ ℝ,
      (∀ x, (e x : UnitAddCircle) = P.proj x) ∧
        ∀ (n : ℤ) (x : P.E), e (op (Multiplicative.ofAdd n) • x) = e x + n :=
  ⟨PrincipalBundle.realLine, Homeomorph.refl ℝ, fun _ => rfl, fun _ _ => rfl⟩

/-- A surjective covering map, with a discrete group acting on the right by maps that preserve
it, simply transitively on each fibre, is the projection of a principal bundle: a regular
covering with its group of deck transformations. -/
theorem exists_of_isCoveringMap {E : Type u} [TopologicalSpace E] [DiscreteTopology G]
    [MulAction Gᵐᵒᵖ E] [ContinuousSMul Gᵐᵒᵖ E] (p : E → B) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) (hinv : ∀ (g : Gᵐᵒᵖ) (x : E), p (g • x) = p x)
    (htrans : ∀ x y : E, p x = p y → ∃! g : Gᵐᵒᵖ, g • x = y) :
    ∃ P : PrincipalBundle.{u} G B, ∃ e : P.E ≃ₜ E,
      (∀ x, p (e x) = P.proj x) ∧ ∀ (g : Gᵐᵒᵖ) (x : P.E), e (g • x) = g • e x :=
  ⟨PrincipalBundle.ofIsCoveringMap p hp hsurj hinv htrans, Homeomorph.refl E, fun _ => rfl,
    fun _ _ => rfl⟩

/-! ### Non-examples -/

/-- A nontrivial group does not act trivially on the total space of a principal bundle over a
nonempty base. -/
theorem not_forall_smul_eq [Nontrivial G] [Nonempty B] (P : PrincipalBundle.{u} G B) :
    ¬ ∀ (g : G) (p : P.E), op g • p = p := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨p, -⟩ := P.surjective_proj (Classical.arbitrary B)
  exact hg (P.eq_one_of_smul_eq (h g p))

/-- The projection of a principal bundle for a nontrivial group over a nonempty base is not
injective: the identity map of a space is not a principal bundle. -/
theorem not_injective_proj [Nontrivial G] [Nonempty B] (P : PrincipalBundle.{u} G B) :
    ¬ Function.Injective P.proj := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨p, -⟩ := P.surjective_proj (Classical.arbitrary B)
  exact hg (P.eq_one_of_smul_eq (h (P.proj_smul (op g) p)))

/-- The real line over the circle `ℝ / ℤ` is not a principal bundle for the integers acting by
the even translations `t · n = t + 2 n`: the action is free and preserves the fibres, but the
points `0` and `1` of one fibre are not in one orbit. -/
theorem not_exists_realLine_even :
    ¬ ∃ P : PrincipalBundle.{0} (Multiplicative ℤ) UnitAddCircle, ∃ e : P.E ≃ₜ ℝ,
      (∀ x, (e x : UnitAddCircle) = P.proj x) ∧
        ∀ (n : ℤ) (x : P.E), e (op (Multiplicative.ofAdd n) • x) = e x + 2 * n := by
  rintro ⟨P, e, hproj, hsmul⟩
  have h01 : P.proj (e.symm 0) = P.proj (e.symm 1) := by
    rw [← hproj, ← hproj, e.apply_symm_apply, e.apply_symm_apply]
    exact (AddCircle.coe_period (1 : ℝ)).symm
  obtain ⟨g, hg⟩ := P.proj_eq_iff.mp h01
  have h1 := hsmul (Multiplicative.toAdd g) (e.symm 0)
  rw [ofAdd_toAdd, hg, e.apply_symm_apply, e.apply_symm_apply, zero_add] at h1
  have h2 : (1 : ℤ) = 2 * Multiplicative.toAdd g := by exact_mod_cast h1
  omega

/-! ### Numerable bundles -/

/-- A principal bundle is numerable exactly when it is equivariantly trivial over the members of
a numerable open cover of its base: a locally finite cover by positivity sets of continuous
functions. -/
theorem isNumerable_iff_exists_isNumerableCover (P : PrincipalBundle.{u} G B) :
    P.IsNumerable ↔ ∃ O : Set (Set B), IsNumerableCover (fun U : O ↦ (U : Set B)) ∧
      ∀ U ∈ O, ∃ e : Trivialization G P.proj, e.baseSet = U ∧
        ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g := by
  constructor
  · rintro ⟨ρ, hρ⟩
    let f : {e : Trivialization G P.proj //
        ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g} → Set B :=
      fun e ↦ {b | 0 < ρ e b}
    have hf : ∀ e, IsOpen (f e) := fun e ↦ isOpen_lt continuous_const (ρ e).continuous
    refine ⟨range f, ⟨?_, (ρ.locallyFinite.subset fun e _ hb ↦ hb.ne').on_range, ?_⟩, ?_⟩
    · refine eq_univ_of_forall fun b ↦ mem_iUnion.2 ?_
      obtain ⟨e, he⟩ := ρ.exists_pos (mem_univ b)
      exact ⟨⟨f e, e, rfl⟩, he⟩
    · rintro ⟨_, e, rfl⟩
      exact ⟨⟨fun b ↦ ⟨ρ e b, ρ.nonneg e b, ρ.le_one e b⟩, (ρ e).continuous.subtype_mk _⟩, rfl⟩
    · rintro _ ⟨e, rfl⟩
      refine ⟨e.1.restrOpen _ (hf e), inter_eq_right.2 fun b hb ↦
        hρ e (subset_tsupport _ (ne_of_gt hb)), fun p hp g ↦ e.2 p ?_ g⟩
      exact e.1.mem_source.2 ((e.1.restrOpen _ (hf e)).mem_source.1 hp).1
  · rintro ⟨O, hO, htriv⟩
    choose φ hφb hφe using htriv
    choose lam hlam using hO.exists_support_eq
    let T := {e : Trivialization G P.proj //
      ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g}
    let ψ : O → T := fun U ↦ ⟨φ U.1 U.2, hφe U.1 U.2⟩
    have hψ : Function.Injective ψ := fun U V h ↦ Subtype.ext <| by
      rw [← hφb U.1 U.2, ← hφb V.1 V.2]
      exact congrArg (fun e : T ↦ e.1.baseSet) h
    classical
    let f : T → B → ℝ := fun e ↦
      if h : ∃ U, ψ U = e then fun b ↦ (lam h.choose b : ℝ) else 0
    have hfψ : ∀ U, f (ψ U) = fun b ↦ (lam U b : ℝ) := fun U ↦ by
      have h : ∃ V, ψ V = ψ U := ⟨U, rfl⟩
      simp only [f, dif_pos h, hψ h.choose_spec]
    have hfc : ∀ e, Continuous (f e) := fun e ↦ by
      by_cases h : ∃ U, ψ U = e
      · obtain ⟨U, rfl⟩ := h
        rw [hfψ]; exact continuous_subtype_val.comp (lam U).continuous
      · simp only [f, dif_neg h]; exact continuous_const
    have hf0 : ∀ e b, 0 ≤ f e b := fun e b ↦ by
      by_cases h : ∃ U, ψ U = e
      · obtain ⟨U, rfl⟩ := h
        rw [hfψ]; exact (lam U b).2.1
      · simp only [f, dif_neg h, Pi.zero_apply, le_refl]
    have hfU : ∀ e b, 0 < f e b → b ∈ e.1.baseSet := fun e b hb ↦ by
      by_cases h : ∃ U, ψ U = e
      · obtain ⟨U, rfl⟩ := h
        rw [hfψ] at hb
        change b ∈ (φ U.1 U.2).baseSet
        rw [hφb, ← hlam U]
        exact hb
      · simp only [f, dif_neg h, Pi.zero_apply, lt_irrefl] at hb
    have hlf : LocallyFinite fun e ↦ Function.support (f e) := fun x ↦ by
      obtain ⟨t, ht, hfin⟩ := hO.locallyFinite x
      refine ⟨t, ht, (hfin.image ψ).subset ?_⟩
      rintro e ⟨b, hb, hbt⟩
      by_cases h : ∃ U, ψ U = e
      · obtain ⟨U, rfl⟩ := h
        refine ⟨U, ⟨b, ?_, hbt⟩, rfl⟩
        show b ∈ (U : Set B)
        rw [← hlam U]
        have hb' : f (ψ U) b ≠ 0 := hb
        rw [hfψ] at hb'
        exact lt_of_le_of_ne (lam U b).2.1 (Ne.symm hb')
      · simp only [f, dif_neg h, Pi.zero_apply, Function.mem_support, ne_eq,
          not_true_eq_false] at hb
    have hpos : ∀ b, ∃ e, 0 < f e b := fun b ↦ by
      obtain ⟨U, hU⟩ := mem_iUnion.1 (hO.iUnion_eq ▸ mem_univ b : b ∈ ⋃ U : O, (U : Set B))
      refine ⟨ψ U, ?_⟩
      rw [hfψ]
      rw [← hlam U] at hU
      exact hU
    have hfin : ∀ b, (Function.support fun e ↦ f e b).Finite := fun b ↦ hlf.point_finite b
    have hfin2 : ∀ b, (Function.support fun e ↦ f e b ^ 2).Finite := fun b ↦
      (hfin b).subset fun e he ↦ by
        rw [Function.mem_support] at he ⊢
        exact fun h ↦ he (by rw [h, sq, zero_mul])
    let σ : B → ℝ := fun b ↦ ∑ᶠ e, f e b
    let q : B → ℝ := fun b ↦ ∑ᶠ e, f e b ^ 2
    have hσc : Continuous σ := continuous_finsum hfc hlf
    have hqc : Continuous q := continuous_finsum (fun e ↦ (hfc e).pow 2)
      (hlf.subset fun e b hb ↦ by
        rw [Function.mem_support] at hb ⊢
        exact fun h ↦ hb (by rw [h, sq, zero_mul]))
    have hσ : ∀ b, 0 < σ b := fun b ↦ by
      obtain ⟨e, he⟩ := hpos b
      exact he.trans_le (single_le_finsum e (hfin b) fun e ↦ hf0 e b)
    have hq : ∀ b, 0 < q b := fun b ↦ by
      obtain ⟨e, he⟩ := hpos b
      exact (pow_pos he 2).trans_le (single_le_finsum e (hfin2 b) fun e ↦ sq_nonneg _)
    let c : B → ℝ := fun b ↦ q b / (2 * σ b)
    have hcc : Continuous c :=
      hqc.div (continuous_const.mul hσc) fun b ↦ (mul_pos two_pos (hσ b)).ne'
    have hc : ∀ b, 0 < c b := fun b ↦ div_pos (hq b) (mul_pos two_pos (hσ b))
    have hbig : ∀ b, ∃ e, c b < f e b := fun b ↦ by
      by_contra! H
      have h1 : q b ≤ ∑ᶠ e, f e b * c b :=
        finsum_le_finsum' (hfin2 b) ((hfin b).subset fun e he ↦ by
          rw [Function.mem_support] at he ⊢
          exact fun h ↦ he (by rw [h, zero_mul])) fun e ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_left (H e) (hf0 e b)
      rw [← finsum_mul' _ _ (hfin b)] at h1
      have h2 : σ b * c b = q b / 2 := by
        change σ b * (q b / (2 * σ b)) = q b / 2
        rw [mul_comm 2, ← div_div, mul_div_assoc', mul_div_cancel₀ _ (hσ b).ne']
      have h3 : q b ≤ q b / 2 := h1.trans h2.le
      linarith [hq b]
    let k : T → B → ℝ := fun e b ↦ max (f e b - c b) 0
    have hkc : ∀ e, Continuous (k e) := fun e ↦ ((hfc e).sub hcc).max continuous_const
    have hk0 : ∀ e b, 0 ≤ k e b := fun e b ↦ le_max_right _ _
    have hks : ∀ e, Function.support (k e) ⊆ Function.support (f e) := fun e b hb ↦ by
      rw [Function.mem_support] at hb ⊢
      intro h
      apply hb
      change max (f e b - c b) 0 = 0
      rw [h, zero_sub, max_eq_right (neg_nonpos.2 (hc b).le)]
    have hkt : ∀ e, tsupport (k e) ⊆ e.1.baseSet := fun e ↦ by
      have hcl : IsClosed {b | c b ≤ f e b} := isClosed_le hcc (hfc e)
      refine (closure_minimal (fun b hb ↦ ?_) hcl).trans fun b hb ↦ hfU e b ((hc b).trans_le hb)
      by_contra h
      exact hb (max_eq_right (by linarith [not_le.1 (show ¬ c b ≤ f e b from h)]))
    have hklf : LocallyFinite fun e ↦ Function.support (k e) := hlf.subset hks
    have hkfin : ∀ b, (Function.support fun e ↦ k e b).Finite := fun b ↦ hklf.point_finite b
    let S : B → ℝ := fun b ↦ ∑ᶠ e, k e b
    have hSc : Continuous S := continuous_finsum hkc hklf
    have hS : ∀ b, 0 < S b := fun b ↦ by
      obtain ⟨e, he⟩ := hbig b
      exact (lt_max_of_lt_left (sub_pos.2 he)).trans_le
        (single_le_finsum e (hkfin b) fun e ↦ hk0 e b)
    have hsum : ∀ b, ∑ᶠ e, k e b / S b = 1 := fun b ↦ by
      simp only [div_eq_mul_inv]
      rw [← finsum_mul' _ _ (hkfin b)]
      exact mul_inv_cancel₀ (hS b).ne'
    refine ⟨⟨fun e ↦ ⟨fun b ↦ k e b / S b, (hkc e).div hSc fun b ↦ (hS b).ne'⟩,
      hklf.subset fun e b hb ↦ ?_, fun e b ↦ div_nonneg (hk0 e b) (hS b).le,
      fun b _ ↦ hsum b, fun b ↦ (hsum b).le⟩, fun e ↦ ?_⟩
    · exact fun h ↦ hb (show k e b / S b = 0 by rw [h, zero_div])
    · refine (closure_mono fun b hb ↦ ?_).trans (hkt e)
      exact fun h ↦ hb (show k e b / S b = 0 by rw [h, zero_div])


/-- A principal bundle with a local trivialisation over the whole base that carries the action
to right multiplication is numerable: a globally trivial bundle. -/
theorem isNumerable_of_baseSet_eq_univ (P : PrincipalBundle.{u} G B)
    (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) (h : e.baseSet = univ) :
    P.IsNumerable := by
  classical
  refine ⟨(BumpCovering.single ⟨e, he⟩ univ).toPartitionOfUnity,
    BumpCovering.IsSubordinate.toPartitionOfUnity fun i => ?_⟩
  by_cases hi : i = ⟨e, he⟩
  · subst hi
    rw [h]
    exact subset_univ _
  · have h0 : (BumpCovering.single (⟨e, he⟩ : {e : Trivialization G P.proj //
        ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g}) (univ : Set B)) i = 0 := by
      simp [BumpCovering.coe_single, hi]
    rw [h0]
    simp [tsupport]

/-- The trivial bundle `B × G` is numerable. -/
theorem isNumerable_trivial (B G : Type u) [TopologicalSpace B] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∃ P : PrincipalBundle.{u} G B, P.IsNumerable ∧ ∃ e : P.E ≃ₜ B × G,
      (∀ x, (e x).1 = P.proj x) ∧ ∀ (g : G) (x : P.E), e (op g • x) = ((e x).1, (e x).2 * g) := by
  refine ⟨PrincipalBundle.trivial B G, ?_, Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩
  exact isNumerable_of_baseSet_eq_univ _
    { toOpenPartialHomeomorph := (Homeomorph.refl (B × G)).toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := by simp
      proj_toFun := fun _ _ => rfl } (fun _ _ _ => rfl) rfl

/-- Every principal bundle over a paracompact Hausdorff base is numerable. -/
theorem isNumerable_of_paracompactSpace [T2Space B] [ParacompactSpace B]
    (P : PrincipalBundle.{u} G B) : P.IsNumerable := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := B) isClosed_univ
    (fun e : {e : Trivialization G P.proj //
      ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g} => e.1.baseSet)
    (fun e => e.1.open_baseSet) (fun b _ => by
      obtain ⟨e, hb, he⟩ := P.exists_trivialization b
      exact mem_iUnion.mpr ⟨⟨e, he⟩, hb⟩)
  exact ⟨ρ, hρ⟩

/-- A numerable principal bundle over a nonempty base on which every continuous real function
is constant has a local trivialisation over the whole base that carries the action to right
multiplication: a partition of unity on such a base has a member that vanishes nowhere. -/
theorem exists_baseSet_eq_univ_of_isNumerable [Nonempty B] (P : PrincipalBundle.{u} G B)
    (hP : P.IsNumerable) (hB : ∀ (f : C(B, ℝ)) (x y : B), f x = f y) :
    ∃ e : Trivialization G P.proj,
      (∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) ∧ e.baseSet = univ := by
  obtain ⟨ρ, hρ⟩ := hP
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ (Classical.arbitrary B))
  refine ⟨i.1, i.2, eq_univ_of_forall fun b => hρ i (subset_tsupport _ ?_)⟩
  rw [Function.mem_support, hB (ρ i) b (Classical.arbitrary B)]
  exact hi.ne'

/-- The real line over the circle `ℝ / ℤ` is a numerable bundle that is not trivial: a global
equivariant trivialisation would split the connected line by its integer coordinate. -/
theorem exists_isNumerable_nontrivial :
    ∃ P : PrincipalBundle.{0} (Multiplicative ℤ) UnitAddCircle, P.IsNumerable ∧
      ¬ ∃ e : Trivialization (Multiplicative ℤ) P.proj,
        (∀ p ∈ e.source, ∀ g : Multiplicative ℤ, (e (op g • p)).2 = (e p).2 * g) ∧
          e.baseSet = univ := by
  obtain ⟨P, h, -, hsmul⟩ := exists_realLine
  refine ⟨P, isNumerable_of_paracompactSpace P, fun ⟨e, he, hu⟩ => ?_⟩
  have hsrc : ∀ p : P.E, p ∈ e.source := fun p => e.mem_source.mpr (hu ▸ mem_univ _)
  have hc : Continuous fun t : ℝ => (e (h.symm t)).2 :=
    continuous_snd.comp (e.toOpenPartialHomeomorph.continuousOn.comp_continuous h.symm.continuous
      fun t => hsrc _)
  have hne := he (h.symm 0) (hsrc _) (Multiplicative.ofAdd 1)
  have h1 : op (Multiplicative.ofAdd (1 : ℤ)) • h.symm 0 = h.symm 1 :=
    h.injective (by rw [hsmul, h.apply_symm_apply, h.apply_symm_apply]; norm_num)
  rw [h1, PreconnectedSpace.constant inferInstance hc (x := 1) (y := 0)] at hne
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd (left_eq_mul.mp hne))

/-- The circle with four points: two open points and two closed points, both closed points in the
closure of both open points. -/
inductive FourPointCircle : Type where
  /-- The two open points. -/
  | openPt (i : Bool)
  /-- The two closed points. -/
  | closedPt (j : Bool)

/-- The sign on the arc from the closed point `j` to the open point `i`: one of the four arcs
changes the sheet. -/
def arcSign (j i : Bool) : ℤˣ := if j ∧ i then -1 else 1

/-- The points of the double cover of the four-point circle: a point of the base and a sheet. -/
structure FourPointDoubleCover : Type where
  /-- The point below. -/
  base : FourPointCircle
  /-- The sheet. -/
  sheet : ℤˣ

/-- The topology of the four-point circle: an open set that contains a closed point contains
both open points. -/
@[reducible]
def fourPointTopology : TopologicalSpace FourPointCircle where
  IsOpen s := ∀ j i, FourPointCircle.closedPt j ∈ s → FourPointCircle.openPt i ∈ s
  isOpen_univ _ _ _ := trivial
  isOpen_inter _ _ hs ht j i h := ⟨hs j i h.1, ht j i h.2⟩
  isOpen_sUnion _ hS j i := fun ⟨t, ht, h⟩ => ⟨t, ht, hS t ht j i h⟩

/-- The topology of the double cover: going from a closed point to an open point changes the
sheet by the sign of the arc. -/
@[reducible]
def fourPointCoverTopology : TopologicalSpace FourPointDoubleCover where
  IsOpen s := ∀ j i u, FourPointDoubleCover.mk (.closedPt j) u ∈ s →
    FourPointDoubleCover.mk (.openPt i) (arcSign j i * u) ∈ s
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hs ht j i u h := ⟨hs j i u h.1, ht j i u h.2⟩
  isOpen_sUnion _ hS j i u := fun ⟨t, ht, h⟩ => ⟨t, ht, hS t ht j i u h⟩

/-- Some principal bundle is not numerable: the nontrivial double cover of the four-point
circle, whose base has only constant real functions and whose total space is connected. -/
theorem exists_not_isNumerable :
    ∃ (B : Type) (_ : TopologicalSpace B) (P : PrincipalBundle.{0} ℤˣ B), ¬ P.IsNumerable := by
  let tB : TopologicalSpace FourPointCircle := fourPointTopology
  let tE : TopologicalSpace FourPointDoubleCover := fourPointCoverTopology
  let act : MulAction ℤˣᵐᵒᵖ FourPointDoubleCover :=
    { smul := fun a x => ⟨x.base, x.sheet * a.unop⟩
      one_smul := fun x => congrArg (FourPointDoubleCover.mk x.base) (mul_one x.sheet)
      mul_smul := fun a b x =>
        congrArg (FourPointDoubleCover.mk x.base) (mul_assoc x.sheet b.unop a.unop).symm }
  have : ContinuousSMul ℤˣᵐᵒᵖ FourPointDoubleCover := by
    refine ⟨continuous_prod_of_discrete_left.2 fun a => continuous_def.2 fun s hs j i u h => ?_⟩
    change FourPointDoubleCover.mk _ (arcSign j i * u * a.unop) ∈ s
    rw [mul_assoc]
    exact hs j i _ h
  -- the chart around the closed point `c` sends the point `b` on the sheet `u` to `k c b * u`
  let k : Bool → FourPointCircle → ℤˣ := fun c b =>
    match b with
    | .openPt i => arcSign c i
    | .closedPt _ => 1
  have hk : ∀ c b, k c b * k c b = 1 := fun c b => Int.units_mul_self _
  let U : Bool → Set FourPointCircle := fun c => {b | b ≠ .closedPt !c}
  have hU : ∀ c, IsOpen (U c) := fun c j i _ => nofun
  have hsel : ∀ c j, FourPointCircle.closedPt j ∈ U c → j = c := fun c j h => by
    cases c <;> cases j <;> first | rfl | exact absurd rfl h
  let triv : ∀ c : Bool, Trivialization ℤˣ (FourPointDoubleCover.base) := fun c =>
    { toFun := fun x => (x.base, k c x.base * x.sheet)
      invFun := fun q => ⟨q.1, k c q.1 * q.2⟩
      source := FourPointDoubleCover.base ⁻¹' U c
      target := U c ×ˢ univ
      map_source' := fun _ h => ⟨h, trivial⟩
      map_target' := fun _ h => h.1
      left_inv' := fun x _ => congrArg (FourPointDoubleCover.mk x.base)
        (by rw [← mul_assoc, hk, one_mul])
      right_inv' := fun q _ => Prod.ext rfl (by rw [← mul_assoc, hk, one_mul])
      open_source := fun j i u _ => nofun
      open_target := (hU c).prod isOpen_univ
      continuousOn_toFun := by
        have ho : IsOpen (FourPointDoubleCover.base ⁻¹' U c) := fun j i u _ => nofun
        refine (continuousOn_open_iff ho).2 fun s hs j i u h => ?_
        obtain rfl := hsel c j h.1
        refine ⟨nofun, ?_⟩
        obtain ⟨W, V, hW, -, hW', hV, hWV⟩ := isOpen_prod_iff.1 hs _ _ h.2
        refine hWV ⟨hW j i hW', ?_⟩
        have e : arcSign j i * (arcSign j i * u) = k j (.closedPt j) * u := by
          rw [← mul_assoc, Int.units_mul_self]
        change arcSign j i * (arcSign j i * u) ∈ V
        rw [e]
        exact hV
      continuousOn_invFun := by
        refine continuousOn_prod_of_discrete_right.2 fun v => ?_
        have ho : IsOpen {b | (b, v) ∈ U c ×ˢ (univ : Set ℤˣ)} := fun j i _ => ⟨nofun, trivial⟩
        refine (continuousOn_open_iff ho).2 fun s hs j i h => ?_
        obtain rfl := hsel c j h.1.1
        refine ⟨⟨nofun, trivial⟩, ?_⟩
        have h' : FourPointDoubleCover.mk (.closedPt j) (1 * v) ∈ s := h.2
        rw [one_mul] at h'
        exact hs j i v h'
      baseSet := U c
      open_baseSet := hU c
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  let P : PrincipalBundle.{0} ℤˣ FourPointCircle :=
    { E := FourPointDoubleCover
      proj := FourPointDoubleCover.base
      proj_smul := fun _ _ => rfl
      exists_trivialization := fun b => by
        obtain ⟨c, hc⟩ : ∃ c, b ∈ U c := by
          cases b with
          | openPt i => exact ⟨true, nofun⟩
          | closedPt j => exact ⟨j, fun h => Bool.not_ne_self j (FourPointCircle.closedPt.inj h).symm⟩
        exact ⟨triv c, hc, fun x _ g => (mul_assoc _ x.sheet g).symm⟩ }
  refine ⟨FourPointCircle, tB, P, fun hP => ?_⟩
  have : Nonempty FourPointCircle := ⟨.openPt true⟩
  have hconst : ∀ (f : C(FourPointCircle, ℝ)) (x y : FourPointCircle), f x = f y := by
    intro f
    have h : ∀ j i, f (.closedPt j) = f (.openPt i) := fun j i => Classical.byContradiction
      fun hne => (f.continuous.isOpen_preimage {f (.openPt i)}ᶜ
        isClosed_singleton.isOpen_compl) j i hne rfl
    have key : ∀ x, f x = f (.closedPt true) := by
      rintro (i | j)
      exacts [(h true i).symm, (h j true).trans (h true true).symm]
    exact fun x y => (key x).trans (key y).symm
  obtain ⟨e, he, hu⟩ := exists_baseSet_eq_univ_of_isNumerable P hP hconst
  have hsrc : ∀ p : FourPointDoubleCover, p ∈ e.source := fun p =>
    e.mem_source.mpr (hu ▸ mem_univ _)
  let φ : FourPointDoubleCover → ℤˣ := fun p => (e p).2
  have hφ : Continuous φ := continuous_snd.comp
    (e.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_id hsrc)
  have hloc : ∀ j i u, φ ⟨.openPt i, arcSign j i * u⟩ = φ ⟨.closedPt j, u⟩ := fun j i u =>
    hφ.isOpen_preimage _ (isOpen_discrete {φ ⟨.closedPt j, u⟩}) j i u rfl
  have hflip : φ ⟨.openPt true, -1⟩ = φ ⟨.openPt true, 1⟩ * -1 := by
    refine (congrArg φ ?_).trans (he (⟨.openPt true, 1⟩ : FourPointDoubleCover) (hsrc _) (-1))
    exact congrArg (FourPointDoubleCover.mk _) (one_mul _).symm
  have e₁ := hloc true true 1
  have e₂ := hloc true false 1
  have e₃ := hloc false false 1
  have e₄ := hloc false true 1
  simp only [arcSign, Bool.false_eq_true, and_self, and_false, false_and, ↓reduceIte, mul_one] at e₁ e₂ e₃ e₄
  rw [hflip, ← e₂, e₃, ← e₄] at e₁
  exact absurd (mul_left_cancel (e₁.trans (mul_one _).symm)) (by decide)

end PrincipalBundleObjectSanity
