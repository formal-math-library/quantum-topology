/-
Values of the quantum invariant of closed extended 3-manifolds: transport lemmas.
-/
import Canon.WRT.TQFT
import Canon.Bordism.Extended.Sanity
import Canon.Lemmas.WRT.PairTransport
import Canon.Lemmas.WRT.SurgeryTransport
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Manifold.Orientation.ModelChange
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.Manifold.OverHalfSpaceT2

/-!
# Values of `θ_p` from values of the invariant of Reshetikhin and Turaev

* A connected closed extended 3-manifold `X` of weight `n` with a framed link `L` has the value
  `κ ^ n * v` for every value `v` of the invariant of Reshetikhin and Turaev of the pair
  (`WRT.IsExtendedValue.of_isPairValue`).
* A value of a pair in a manifold charted over `ℝ^m` is a value of the same pair charted over
  the half-space (`WRT.IsPairValue.overHalfSpace`).
* A gluing, along a surface without points, of a connected extended 3-manifold `M` and an
  extended bordism `N` without points has the values `κ ^ (n + n') * v`
  (`WRT.IsGluedValue.of_isPairValue_of_isEmpty`).
* If `κ` is not zero, a disjoint union has the products of the values of its two summands as
  values (`WRT.IsExtendedValue.sum`).
* A gluing, along a surface without points, of two connected extended 3-manifolds has the values
  `κ ^ (n + n') * (v * v')` (`WRT.IsGluedValue.of_isPairValue_of_isPairValue`).
* The 3-sphere of weight `0` is a gluing, along the 2-sphere, of an extended bordism of weight
  `0` and its reverse (`WRT.exists_isGluing_extendedSphere_ball`).
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace WRT

variable {p : ℕ} {A : ℂˣ}

/-- A connected closed extended 3-manifold with a framed link has the value `κ ^ n * v`, where
`n` is its weight and `v` is a value of the invariant of Reshetikhin and Turaev of the manifold
with the framed link: the manifold is its only component. -/
theorem IsExtendedValue.of_isPairValue {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] {X : ExtendedBordismB E E'}
    [ConnectedSpace X.toBordismB.carrier]
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {v : ℂ}
    (hv : IsPairValue p A X.toBordismB.carrier X.toBordismB.orientation L v) :
    IsExtendedValue p A X L (kappa p A ^ X.weight * v) := by
  let φ : X.toBordismB.carrier ≃ₜ (⊤ : TopologicalSpace.Opens X.toBordismB.carrier) :=
    { toFun := fun x => ⟨x, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_id _
      continuous_invFun := continuous_subtype_val }
  have hφ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ φ :=
    Manifold.contMDiff_opens_iff.2 contMDiff_id
  have hφo : X.toBordismB.orientation.Preserves (X.toBordismB.orientation.restrictOpens ⊤) φ :=
    Manifold.Orientation.Preserves.of_inverse
      (X.toBordismB.orientation.restrictOpens_preserves ⊤) (fun _ => rfl)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
      (hφ.mdifferentiable (by norm_num))
  have hΛ : ((L.map φ : Skein.FramedLink (𝓡∂ (2 + 1))
      (⊤ : TopologicalSpace.Opens X.toBordismB.carrier)) : Set _) =
      φ '' (L : Set X.toBordismB.carrier) :=
    Skein.FramedLink.coe_map hφ φ.injective hφo L
  refine ⟨inferInstance, inferInstance, 1, fun _ => ⊤, fun _ => v, fun _ => ?_,
    fun i j hij => absurd (Subsingleton.elim i j) hij, ?_,
    fun _ => ⟨X.toBordismB.orientation.restrictOpens ⊤, L.map φ,
      X.toBordismB.orientation.restrictOpens_preserves ⊤, ?_, hv.of_homeomorph φ hφ hφo hΛ⟩, ?_⟩
  · simp only [TopologicalSpace.Opens.coe_top]
    exact isConnected_univ
  · simp only [TopologicalSpace.Opens.coe_top, Set.iUnion_const]
  · rw [hΛ]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x.1, hx, rfl⟩
  · rw [Fin.prod_univ_one]

/-- A value of the invariant of a pair in a manifold charted over `ℝ^m` is a value of the same
pair when the manifold is charted over the half-space of dimension `m`. -/
theorem IsPairValue.overHalfSpace {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M]
    {o : Manifold.Orientation (𝓡 m) M} {Λ : Skein.FramedLink (𝓡 m) M} {v : ℂ}
    (h : IsPairValue p A M o Λ v) :
    IsPairValue p A (Manifold.OverHalfSpace m M) (Manifold.OverHalfSpace.orientation m o)
      (Λ.map (Manifold.OverHalfSpace.diffeomorph m M ∞)) v :=
  have ho : o.Preserves (Manifold.OverHalfSpace.orientation m o)
      (Manifold.OverHalfSpace.diffeomorph m M ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  h.of_homeomorph (Manifold.OverHalfSpace.diffeomorph m M ∞).toHomeomorph
    (Manifold.OverHalfSpace.diffeomorph m M ∞).contMDiff ho
    (Skein.FramedLink.coe_map (Manifold.OverHalfSpace.diffeomorph m M ∞).contMDiff
      (Manifold.OverHalfSpace.diffeomorph m M ∞).injective ho Λ)

/-- A gluing, along a surface without points, of a connected extended 3-manifold `M` with a
framed link `L` and an extended bordism `N` without points has the value `κ ^ (n + n') * v`,
where `n` and `n'` are the weights of `M` and `N` and `v` is a value of the invariant of
Reshetikhin and Turaev of `M` with `L`: the gluing is a copy of `M` with the weight `n + n'`. -/
theorem IsGluedValue.of_isPairValue_of_isEmpty {F S E' : ExtendedSurface}
    [IsEmpty F.surface.carrier] [IsEmpty S.surface.carrier] {M : ExtendedBordismB F S} [ConnectedSpace M.toBordismB.carrier]
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier} (N : ExtendedBordismB S E')
    [IsEmpty N.toBordismB.carrier] {v : ℂ}
    (hv : IsPairValue p A M.toBordismB.carrier M.toBordismB.orientation L v) :
    IsGluedValue p A M L N ∅ (kappa p A ^ (M.weight + N.weight) * v) := by
  have : IsEmpty E'.surface.carrier := Function.isEmpty N.toBordismB.outEnd
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing M N
  have hB := hX.toBordism_isGluing
  have hout : ∀ w : M.toBordismB.carrier,
      w ∉ M.toBordismB.outCollar '' {q | q.1.1 0 = 0} := by
    rintro w ⟨q, -, -⟩
    exact isEmptyElim q.2
  have hsurj : Function.Surjective j₁ := by
    intro x
    have hx : x ∈ Set.range j₁ ∪ Set.range j₂ := hB.range_union ▸ Set.mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, -⟩
    · exact ⟨w, rfl⟩
    · exact isEmptyElim w
  have hsm : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ := fun w =>
    (hB.isLocalDiffeomorphAt_left w (hout w)).contMDiffAt
  have hor : M.toBordismB.orientation.Preserves X.toBordismB.orientation j₁ := fun w =>
    hB.preservesAt_left w (hout w)
  let φ : M.toBordismB.carrier ≃ₜ X.toBordismB.carrier :=
    hB.continuous_left.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective j₁ ⟨hB.injective_left, hsurj⟩)
  have hφ : ⇑φ = j₁ := rfl
  have hconn : ConnectedSpace X.toBordismB.carrier :=
    hsurj.connectedSpace hB.continuous_left
  have hΛ : ((L.map j₁ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
      Set X.toBordismB.carrier) = j₁ '' (L : Set M.toBordismB.carrier) :=
    Skein.FramedLink.coe_map hsm hB.injective_left hor L
  have hval : IsPairValue p A X.toBordismB.carrier X.toBordismB.orientation (L.map j₁) v :=
    hv.of_homeomorph φ (hφ ▸ hsm) (hφ ▸ hor) (hφ ▸ hΛ)
  refine ⟨X, L.map j₁, j₁, j₂, hX, ?_, ?_⟩
  · rw [hΛ, Skein.FramedLink.coe_empty, Set.image_empty, Set.union_empty]
  · rw [← hX.weight_eq_add_of_isEmpty]
    exact IsExtendedValue.of_isPairValue hval

section Summand

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M'] [IsManifold (𝓡∂ (2 + 1)) ∞ M']
  [T2Space M] [T2Space M']

/-- The image of an open subset of `M` in the disjoint union `M ⊕ M'`. -/
def inlOpens (U : TopologicalSpace.Opens M) : TopologicalSpace.Opens (M ⊕ M') :=
  ⟨Sum.inl '' (U : Set M), isOpenMap_inl _ U.isOpen⟩

/-- The image of an open subset of `M'` in the disjoint union `M ⊕ M'`. -/
def inrOpens (U : TopologicalSpace.Opens M') : TopologicalSpace.Opens (M ⊕ M') :=
  ⟨Sum.inr '' (U : Set M'), isOpenMap_inr _ U.isOpen⟩

/-- The point of an open subset of `M` that a point of its image in `M ⊕ M'` comes from. -/
def inlOpensInv (U : TopologicalSpace.Opens M) (a₀ : M)
    (y : (inlOpens U : TopologicalSpace.Opens (M ⊕ M'))) : U :=
  ⟨Sum.elim id (fun _ => a₀) y.1, by
    obtain ⟨y, a, ha, rfl⟩ := y
    exact ha⟩

/-- An open subset of `M` is homeomorphic to its image in `M ⊕ M'`. -/
def inlOpensHomeomorph (U : TopologicalSpace.Opens M) (a₀ : M) :
    U ≃ₜ (inlOpens U : TopologicalSpace.Opens (M ⊕ M')) :=
  { toFun := fun x => ⟨Sum.inl x.1, Set.mem_image_of_mem Sum.inl x.2⟩
    invFun := inlOpensInv U a₀
    left_inv := fun _ => rfl
    right_inv := fun y => by
      obtain ⟨y, a, ha, rfl⟩ := y
      rfl
    continuous_toFun := Continuous.subtype_mk (continuous_inl.comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk
      ((continuous_id.sumElim continuous_const).comp continuous_subtype_val) _ }

/-- The point of an open subset of `M'` that a point of its image in `M ⊕ M'` comes from. -/
def inrOpensInv (U : TopologicalSpace.Opens M') (a₀ : M')
    (y : (inrOpens U : TopologicalSpace.Opens (M ⊕ M'))) : U :=
  ⟨Sum.elim (fun _ => a₀) id y.1, by
    obtain ⟨y, a, ha, rfl⟩ := y
    exact ha⟩

/-- An open subset of `M'` is homeomorphic to its image in `M ⊕ M'`. -/
def inrOpensHomeomorph (U : TopologicalSpace.Opens M') (a₀ : M') :
    U ≃ₜ (inrOpens U : TopologicalSpace.Opens (M ⊕ M')) :=
  { toFun := fun x => ⟨Sum.inr x.1, Set.mem_image_of_mem Sum.inr x.2⟩
    invFun := inrOpensInv U a₀
    left_inv := fun _ => rfl
    right_inv := fun y => by
      obtain ⟨y, a, ha, rfl⟩ := y
      rfl
    continuous_toFun := Continuous.subtype_mk (continuous_inr.comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk
      ((continuous_const.sumElim continuous_id).comp continuous_subtype_val) _ }

/-- A value of a component of `M` is a value of its image in `M ⊕ M'`, with the part of a
framed link of the disjoint union whose points in `M` are those of the link of `M`. -/
theorem exists_isPairValue_inlOpens (o : Manifold.Orientation (𝓡∂ (2 + 1)) M)
    (o' : Manifold.Orientation (𝓡∂ (2 + 1)) M') (L : Skein.FramedLink (𝓡∂ (2 + 1)) M)
    (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M ⊕ M'))
    (hL : ∀ a : M, Sum.inl a ∈ L'' ↔ a ∈ L) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M).Nonempty) {v : ℂ}
    (h : ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) U) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) U),
      oU.Preserves o Subtype.val ∧ (Λ : Set U) = Subtype.val ⁻¹' (L : Set M) ∧
        IsPairValue p A U oU Λ v) :
    ∃ (oV : Manifold.Orientation (𝓡∂ (2 + 1)) (inlOpens U : TopologicalSpace.Opens (M ⊕ M')))
      (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (inlOpens U : TopologicalSpace.Opens (M ⊕ M'))),
      oV.Preserves (o.sum o') Subtype.val ∧
        (Λ : Set (inlOpens U : TopologicalSpace.Opens (M ⊕ M'))) =
          Subtype.val ⁻¹' (L'' : Set (M ⊕ M')) ∧
        IsPairValue p A (inlOpens U : TopologicalSpace.Opens (M ⊕ M')) oV Λ v := by
  obtain ⟨oU, Λ, hpres, hΛ, hpair⟩ := h
  have hoU := Manifold.Orientation.eq_restrictOpens_of_preserves hpres
  subst hoU
  obtain ⟨a₀, -⟩ := hU
  let ψ := inlOpensHomeomorph (M' := M') U a₀
  have hψ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ :=
    Manifold.contMDiff_opens_iff.2 (ContMDiff.inl.comp contMDiff_subtype_val)
  have hψo : (o.restrictOpens U).Preserves ((o.sum o').restrictOpens (inlOpens U)) ψ :=
    Manifold.Orientation.preserves_restrictOpens_of_eq (φ := Sum.inl) ContMDiff.inl
      (fun x => Manifold.Orientation.preserves_inl o o' x) fun _ => rfl
  have hc : ((Λ.map ψ : Skein.FramedLink (𝓡∂ (2 + 1))
      (inlOpens U : TopologicalSpace.Opens (M ⊕ M'))) : Set _) = ψ '' (Λ : Set U) :=
    Skein.FramedLink.coe_map hψ ψ.injective hψo Λ
  refine ⟨(o.sum o').restrictOpens (inlOpens U), Λ.map ψ,
    (o.sum o').restrictOpens_preserves (inlOpens U), ?_, hpair.of_homeomorph ψ hψ hψo hc⟩
  rw [hc, hΛ]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hL x.1).2 hx
  · intro hy
    obtain ⟨a, ha, hya⟩ := y.2
    refine ⟨⟨a, ha⟩, ?_, Subtype.ext hya⟩
    have hy' : y.1 ∈ L'' := hy
    rw [← hya] at hy'
    exact (hL a).1 hy'

/-- A value of a component of `M'` is a value of its image in `M ⊕ M'`, with the part of a
framed link of the disjoint union whose points in `M'` are those of the link of `M'`. -/
theorem exists_isPairValue_inrOpens (o : Manifold.Orientation (𝓡∂ (2 + 1)) M)
    (o' : Manifold.Orientation (𝓡∂ (2 + 1)) M') (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M')
    (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M ⊕ M'))
    (hL : ∀ a : M', Sum.inr a ∈ L'' ↔ a ∈ L') (U : TopologicalSpace.Opens M')
    (hU : (U : Set M').Nonempty) {v : ℂ}
    (h : ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) U) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) U),
      oU.Preserves o' Subtype.val ∧ (Λ : Set U) = Subtype.val ⁻¹' (L' : Set M') ∧
        IsPairValue p A U oU Λ v) :
    ∃ (oV : Manifold.Orientation (𝓡∂ (2 + 1)) (inrOpens U : TopologicalSpace.Opens (M ⊕ M')))
      (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (inrOpens U : TopologicalSpace.Opens (M ⊕ M'))),
      oV.Preserves (o.sum o') Subtype.val ∧
        (Λ : Set (inrOpens U : TopologicalSpace.Opens (M ⊕ M'))) =
          Subtype.val ⁻¹' (L'' : Set (M ⊕ M')) ∧
        IsPairValue p A (inrOpens U : TopologicalSpace.Opens (M ⊕ M')) oV Λ v := by
  obtain ⟨oU, Λ, hpres, hΛ, hpair⟩ := h
  have hoU := Manifold.Orientation.eq_restrictOpens_of_preserves hpres
  subst hoU
  obtain ⟨a₀, -⟩ := hU
  let ψ := inrOpensHomeomorph (M := M) U a₀
  have hψ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ :=
    Manifold.contMDiff_opens_iff.2 (ContMDiff.inr.comp contMDiff_subtype_val)
  have hψo : (o'.restrictOpens U).Preserves ((o.sum o').restrictOpens (inrOpens U)) ψ :=
    Manifold.Orientation.preserves_restrictOpens_of_eq (φ := Sum.inr) ContMDiff.inr
      (fun x => Manifold.Orientation.preserves_inr o o' x) fun _ => rfl
  have hc : ((Λ.map ψ : Skein.FramedLink (𝓡∂ (2 + 1))
      (inrOpens U : TopologicalSpace.Opens (M ⊕ M'))) : Set _) = ψ '' (Λ : Set U) :=
    Skein.FramedLink.coe_map hψ ψ.injective hψo Λ
  refine ⟨(o.sum o').restrictOpens (inrOpens U), Λ.map ψ,
    (o.sum o').restrictOpens_preserves (inrOpens U), ?_, hpair.of_homeomorph ψ hψ hψo hc⟩
  rw [hc, hΛ]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hL x.1).2 hx
  · intro hy
    obtain ⟨a, ha, hya⟩ := y.2
    refine ⟨⟨a, ha⟩, ?_, Subtype.ext hya⟩
    have hy' : y.1 ∈ L'' := hy
    rw [← hya] at hy'
    exact (hL a).1 hy'

end Summand

/-- **Multiplicativity for disjoint unions.**  If `κ` is not zero, a disjoint union of two
extended bordisms with framed links, with the union of the two links, has the product of a value
of the first and a value of the second as a value: its components are the components of the
two, and its weight is the sum of the weights. -/
theorem IsExtendedValue.sum {E E' F F' : ExtendedSurface} {X : ExtendedBordismB E E'}
    {X' : ExtendedBordismB F F'} {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {L' : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier}
    {L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (X.sum X').toBordismB.carrier} {z z' : ℂ}
    (h : IsExtendedValue p A X L z) (h' : IsExtendedValue p A X' L' z')
    (hL : (L'' : Set (X.sum X').toBordismB.carrier) =
      Sum.inl '' (L : Set X.toBordismB.carrier) ∪ Sum.inr '' (L' : Set X'.toBordismB.carrier))
    (hκ : kappa p A ≠ 0) : IsExtendedValue p A (X.sum X') L'' (z * z') := by
  obtain ⟨hE, hE', n, U, v, hconn, hdisj, hcover, hval, rfl⟩ := h
  obtain ⟨hF, hF', n', U', v', hconn', hdisj', hcover', hval', rfl⟩ := h'
  have hLl : ∀ a : X.toBordismB.carrier,
      (Sum.inl a : (X.sum X').toBordismB.carrier) ∈ L'' ↔ a ∈ L := by
    intro a
    constructor
    · intro ha
      have ha' : (Sum.inl a : (X.sum X').toBordismB.carrier) ∈
          (L'' : Set (X.sum X').toBordismB.carrier) := ha
      rw [hL] at ha'
      rcases ha' with ⟨b, hb, hab⟩ | ⟨b, -, hab⟩
      · rwa [← Sum.inl.inj hab]
      · exact absurd hab Sum.inr_ne_inl
    · intro ha
      have ha' : (Sum.inl a : (X.sum X').toBordismB.carrier) ∈
          (L'' : Set (X.sum X').toBordismB.carrier) := by
        rw [hL]
        exact Or.inl ⟨a, ha, rfl⟩
      exact ha'
  have hLr : ∀ a : X'.toBordismB.carrier,
      (Sum.inr a : (X.sum X').toBordismB.carrier) ∈ L'' ↔ a ∈ L' := by
    intro a
    constructor
    · intro ha
      have ha' : (Sum.inr a : (X.sum X').toBordismB.carrier) ∈
          (L'' : Set (X.sum X').toBordismB.carrier) := ha
      rw [hL] at ha'
      rcases ha' with ⟨b, -, hab⟩ | ⟨b, hb, hab⟩
      · exact absurd hab Sum.inl_ne_inr
      · rwa [← Sum.inr.inj hab]
    · intro ha
      have ha' : (Sum.inr a : (X.sum X').toBordismB.carrier) ∈
          (L'' : Set (X.sum X').toBordismB.carrier) := by
        rw [hL]
        exact Or.inr ⟨a, ha, rfl⟩
      exact ha'
  let W : Fin (n + n') → TopologicalSpace.Opens (X.sum X').toBordismB.carrier :=
    Fin.append (fun i => inlOpens (M' := X'.toBordismB.carrier) (U i))
      (fun j => inrOpens (M := X.toBordismB.carrier) (U' j))
  have hWl : ∀ i, W (Fin.castAdd n' i) = inlOpens (M' := X'.toBordismB.carrier) (U i) :=
    fun i => Fin.append_left _ _ i
  have hWr : ∀ j, W (Fin.natAdd n j) = inrOpens (M := X.toBordismB.carrier) (U' j) :=
    fun j => Fin.append_right _ _ j
  have hmemL : ∀ (i : Fin n) (x : (X.sum X').toBordismB.carrier),
      x ∈ W (Fin.castAdd n' i) ↔ ∃ a ∈ U i, Sum.inl a = x := by
    intro i x
    rw [hWl i]
    rfl
  have hmemR : ∀ (j : Fin n') (x : (X.sum X').toBordismB.carrier),
      x ∈ W (Fin.natAdd n j) ↔ ∃ a ∈ U' j, Sum.inr a = x := by
    intro j x
    rw [hWr j]
    rfl
  refine ⟨inferInstance, inferInstance, n + n', W, Fin.append v v', ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [hWl i]
      exact (hconn i).image (Sum.inl : X.toBordismB.carrier → X.toBordismB.carrier ⊕
        X'.toBordismB.carrier) continuous_inl.continuousOn
    · rw [hWr j]
      exact (hconn' j).image (Sum.inr : X'.toBordismB.carrier → X.toBordismB.carrier ⊕
        X'.toBordismB.carrier) continuous_inr.continuousOn
  · intro k l
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l <;> intro hkl <;>
      rw [disjoint_iff_inf_le] <;> rintro x ⟨hx1, hx2⟩
    · obtain ⟨a, ha, rfl⟩ := (hmemL i x).1 hx1
      obtain ⟨b, hb, hab⟩ := (hmemL i' _).1 hx2
      have hii : i ≠ i' := fun h => hkl (by rw [h])
      rw [Sum.inl.inj hab] at hb
      exact (hdisj i i' hii).le_bot (show a ∈ U i ⊓ U i' from ⟨ha, hb⟩)
    · obtain ⟨a, ha, rfl⟩ := (hmemL i x).1 hx1
      obtain ⟨b, hb, hab⟩ := (hmemR j' _).1 hx2
      exact absurd hab Sum.inr_ne_inl
    · obtain ⟨a, ha, rfl⟩ := (hmemR j x).1 hx1
      obtain ⟨b, hb, hab⟩ := (hmemL i' _).1 hx2
      exact absurd hab Sum.inl_ne_inr
    · obtain ⟨a, ha, rfl⟩ := (hmemR j x).1 hx1
      obtain ⟨b, hb, hab⟩ := (hmemR j' _).1 hx2
      have hjj : j ≠ j' := fun h => hkl (by rw [h])
      rw [Sum.inr.inj hab] at hb
      exact (hdisj' j j' hjj).le_bot (show a ∈ U' j ⊓ U' j' from ⟨ha, hb⟩)
  · refine Set.eq_univ_of_forall fun x => ?_
    rcases x with a | a
    · have ha : a ∈ ⋃ i, (U i : Set X.toBordismB.carrier) := hcover ▸ Set.mem_univ a
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
      exact Set.mem_iUnion.2 ⟨Fin.castAdd n' i, (hmemL i _).2 ⟨a, hi, rfl⟩⟩
    · have ha : a ∈ ⋃ j, (U' j : Set X'.toBordismB.carrier) := hcover' ▸ Set.mem_univ a
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ha
      exact Set.mem_iUnion.2 ⟨Fin.natAdd n j, (hmemR j _).2 ⟨a, hj, rfl⟩⟩
  · intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left]
      have key : ∀ V : TopologicalSpace.Opens (X.sum X').toBordismB.carrier,
          V = inlOpens (M' := X'.toBordismB.carrier) (U i) →
          ∃ (oV : Manifold.Orientation (𝓡∂ (2 + 1)) V) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) V),
            oV.Preserves (X.sum X').toBordismB.orientation Subtype.val ∧
              (Λ : Set V) = Subtype.val ⁻¹' (L'' : Set (X.sum X').toBordismB.carrier) ∧
              IsPairValue p A V oV Λ (v i) := by
        rintro V rfl
        exact exists_isPairValue_inlOpens X.toBordismB.orientation X'.toBordismB.orientation L
          L'' hLl (U i) (hconn i).nonempty (hval i)
      exact key _ (hWl i)
    · rw [Fin.append_right]
      have key : ∀ V : TopologicalSpace.Opens (X.sum X').toBordismB.carrier,
          V = inrOpens (M := X.toBordismB.carrier) (U' j) →
          ∃ (oV : Manifold.Orientation (𝓡∂ (2 + 1)) V) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) V),
            oV.Preserves (X.sum X').toBordismB.orientation Subtype.val ∧
              (Λ : Set V) = Subtype.val ⁻¹' (L'' : Set (X.sum X').toBordismB.carrier) ∧
              IsPairValue p A V oV Λ (v' j) := by
        rintro V rfl
        exact exists_isPairValue_inrOpens X.toBordismB.orientation X'.toBordismB.orientation L'
          L'' hLr (U' j) (hconn' j).nonempty (hval' j)
      exact key _ (hWr j)
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    show _ = kappa p A ^ (X.weight + X'.weight) * _
    rw [zpow_add₀ hκ]
    ring

section Range

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M'] [IsManifold (𝓡∂ (2 + 1)) ∞ M']
  [T2Space M] [T2Space M']

/-- A value of a compact manifold `M` is a value of an open subset of `M'` which is the image of
`M` under a smooth injective orientation-preserving map `j`, with the part of a framed link of
`M'` whose points `j a` are those with `a` in the link of `M`. -/
theorem exists_isPairValue_range (o : Manifold.Orientation (𝓡∂ (2 + 1)) M)
    (o' : Manifold.Orientation (𝓡∂ (2 + 1)) M') [CompactSpace M] [T2Space M'] {j : M → M'}
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hinj : Function.Injective j)
    (hor : o.Preserves o' j) (U : TopologicalSpace.Opens M') (hU : (U : Set M') = Set.range j)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M) (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M')
    (hL : ∀ a : M, j a ∈ L' ↔ a ∈ L) {v : ℂ} (h : IsPairValue p A M o L v) :
    ∃ (oV : Manifold.Orientation (𝓡∂ (2 + 1)) U) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) U),
      oV.Preserves o' Subtype.val ∧ (Λ : Set U) = Subtype.val ⁻¹' (L' : Set M') ∧
        IsPairValue p A U oV Λ v := by
  let φ : M ≃ₜ (⊤ : TopologicalSpace.Opens M) :=
    { toFun := fun x => ⟨x, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_id _
      continuous_invFun := continuous_subtype_val }
  have hφ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ φ :=
    Manifold.contMDiff_opens_iff.2 contMDiff_id
  have hφo : o.Preserves (o.restrictOpens ⊤) φ :=
    Manifold.Orientation.Preserves.of_inverse (o.restrictOpens_preserves ⊤) (fun _ => rfl)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
      (hφ.mdifferentiable (by norm_num))
  have hΛ : ((L.map φ : Skein.FramedLink (𝓡∂ (2 + 1)) (⊤ : TopologicalSpace.Opens M)) :
      Set _) = φ '' (L : Set M) :=
    Skein.FramedLink.coe_map hφ φ.injective hφo L
  have h1 := h.of_homeomorph φ hφ hφo hΛ
  have : CompactSpace (⊤ : TopologicalSpace.Opens M) := φ.compactSpace
  have hmem : ∀ x : (⊤ : TopologicalSpace.Opens M), j x.1 ∈ U := fun x => by
    have : j x.1 ∈ (U : Set M') := hU ▸ Set.mem_range_self x.1
    exact this
  let e : (⊤ : TopologicalSpace.Opens M) ≃ U :=
    Equiv.ofBijective (fun x => ⟨j x.1, hmem x⟩)
      ⟨fun x y hxy => Subtype.ext (hinj (congrArg Subtype.val hxy)), fun y => by
        have hy : y.1 ∈ Set.range j := hU ▸ y.2
        obtain ⟨a, ha⟩ := hy
        exact ⟨⟨a, trivial⟩, Subtype.ext ha⟩⟩
  have hec : Continuous e :=
    Continuous.subtype_mk (hj.continuous.comp continuous_subtype_val) _
  let ψ : (⊤ : TopologicalSpace.Opens M) ≃ₜ U := hec.homeoOfEquivCompactToT2
  have hψ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ :=
    Manifold.contMDiff_opens_iff.2 (hj.comp contMDiff_subtype_val)
  have hψo : (o.restrictOpens ⊤).Preserves (o'.restrictOpens U) ψ :=
    Manifold.Orientation.preserves_restrictOpens_of_eq (φ := j) (hj.of_le (by norm_num))
      (fun x => hor x.1) fun _ => rfl
  have hc : (((L.map φ : Skein.FramedLink (𝓡∂ (2 + 1)) (⊤ : TopologicalSpace.Opens M)).map ψ :
      Skein.FramedLink (𝓡∂ (2 + 1)) U) : Set U) =
      ψ '' ((L.map φ : Skein.FramedLink (𝓡∂ (2 + 1)) (⊤ : TopologicalSpace.Opens M)) : Set _) :=
    Skein.FramedLink.coe_map hψ ψ.injective hψo _
  refine ⟨o'.restrictOpens U, (L.map φ).map ψ, o'.restrictOpens_preserves U, ?_,
    h1.of_homeomorph ψ hψ hψo hc⟩
  rw [hc, hΛ]
  ext y
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
    exact (hL a).2 ha
  · intro hy
    have hy' : y.1 ∈ Set.range j := hU ▸ y.2
    obtain ⟨a, ha⟩ := hy'
    refine ⟨φ a, ⟨a, ?_, rfl⟩, Subtype.ext ha⟩
    have hy2 : y.1 ∈ L' := hy
    rw [← ha] at hy2
    exact (hL a).1 hy2

end Range

/-- A gluing, along a surface without points, of two connected extended 3-manifolds `M` and `N`
with framed links `L` and `K` has the value `κ ^ (n + n') * (v * v')`, where `n` and `n'` are the
weights of `M` and `N` and `v` and `v'` are values of the invariant of Reshetikhin and Turaev of
`M` with `L` and of `N` with `K`: the gluing has the two components `M` and `N`, and the weight
`n + n'`. -/
theorem IsGluedValue.of_isPairValue_of_isPairValue {F S E' : ExtendedSurface}
    [IsEmpty F.surface.carrier] [IsEmpty S.surface.carrier] [IsEmpty E'.surface.carrier]
    {M : ExtendedBordismB F S} [ConnectedSpace M.toBordismB.carrier]
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier} {N : ExtendedBordismB S E'}
    [ConnectedSpace N.toBordismB.carrier]
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {v v' : ℂ}
    (hv : IsPairValue p A M.toBordismB.carrier M.toBordismB.orientation L v)
    (hv' : IsPairValue p A N.toBordismB.carrier N.toBordismB.orientation K v') :
    IsGluedValue p A M L N K (kappa p A ^ (M.weight + N.weight) * (v * v')) := by
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing M N
  have hB := hX.toBordism_isGluing
  have hout : ∀ w : M.toBordismB.carrier,
      w ∉ M.toBordismB.outCollar '' {q | q.1.1 0 = 0} := by
    rintro w ⟨q, -, -⟩
    exact isEmptyElim q.2
  have hin : ∀ w : N.toBordismB.carrier,
      w ∉ N.toBordismB.inCollar '' {q | q.1.1 0 = 0} := by
    rintro w ⟨q, -, -⟩
    exact isEmptyElim q.2
  have hsm₁ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ := fun w =>
    (hB.isLocalDiffeomorphAt_left w (hout w)).contMDiffAt
  have hsm₂ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ := fun w =>
    (hB.isLocalDiffeomorphAt_right w (hin w)).contMDiffAt
  have hor₁ : M.toBordismB.orientation.Preserves X.toBordismB.orientation j₁ := fun w =>
    hB.preservesAt_left w (hout w)
  have hor₂ : N.toBordismB.orientation.Preserves X.toBordismB.orientation j₂ := fun w =>
    hB.preservesAt_right w (hin w)
  have hne : ∀ (w₁ : M.toBordismB.carrier) (w₂ : N.toBordismB.carrier), j₁ w₁ ≠ j₂ w₂ := by
    intro w₁ w₂ h
    obtain ⟨y, -, -⟩ := (hB.eq_iff w₁ w₂).1 h
    exact isEmptyElim y
  have hdisj : Disjoint (Set.range j₁) (Set.range j₂) := by
    rw [Set.disjoint_left]
    rintro x ⟨w₁, rfl⟩ ⟨w₂, h⟩
    exact hne w₁ w₂ h.symm
  have hcompl₁ : Set.range j₁ = (Set.range j₂)ᶜ := by
    ext x
    constructor
    · exact fun hx hx' => Set.disjoint_left.1 hdisj hx hx'
    · intro hx
      have hx' : x ∈ Set.range j₁ ∪ Set.range j₂ := hB.range_union ▸ Set.mem_univ x
      exact hx'.resolve_right hx
  have hcompl₂ : Set.range j₂ = (Set.range j₁)ᶜ := by
    rw [hcompl₁, compl_compl]
  have ho₁ : IsOpen (Set.range j₁) :=
    hcompl₁ ▸ (isCompact_range hB.continuous_right).isClosed.isOpen_compl
  have ho₂ : IsOpen (Set.range j₂) :=
    hcompl₂ ▸ (isCompact_range hB.continuous_left).isClosed.isOpen_compl
  have hΛ₁ : ((L.map j₁ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
      Set X.toBordismB.carrier) = j₁ '' (L : Set M.toBordismB.carrier) :=
    Skein.FramedLink.coe_map hsm₁ hB.injective_left hor₁ L
  have hΛ₂ : ((K.map j₂ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
      Set X.toBordismB.carrier) = j₂ '' (K : Set N.toBordismB.carrier) :=
    Skein.FramedLink.coe_map hsm₂ hB.injective_right hor₂ K
  have hdΛ : Disjoint
      ((L.map j₁ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) : Set X.toBordismB.carrier)
      ((K.map j₂ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
        Set X.toBordismB.carrier) := by
    rw [hΛ₁, hΛ₂]
    exact hdisj.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)
  obtain ⟨LX, hLX⟩ : ∃ LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
      (LX : Set X.toBordismB.carrier) =
        j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) :=
    ⟨(L.map j₁ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier).union (K.map j₂), by
      rw [Skein.FramedLink.coe_union hdΛ, hΛ₁, hΛ₂]⟩
  have hL₁ : ∀ a : M.toBordismB.carrier, j₁ a ∈ LX ↔ a ∈ L := by
    intro a
    have hiff : j₁ a ∈ LX ↔
        j₁ a ∈ j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) := by
      rw [← hLX]
      exact Iff.rfl
    rw [hiff]
    constructor
    · rintro (⟨b, hb, hab⟩ | ⟨b, -, hab⟩)
      · exact hB.injective_left hab ▸ hb
      · exact absurd hab.symm (hne a b)
    · exact fun ha => Or.inl ⟨a, ha, rfl⟩
  have hL₂ : ∀ a : N.toBordismB.carrier, j₂ a ∈ LX ↔ a ∈ K := by
    intro a
    have hiff : j₂ a ∈ LX ↔
        j₂ a ∈ j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) := by
      rw [← hLX]
      exact Iff.rfl
    rw [hiff]
    constructor
    · rintro (⟨b, -, hab⟩ | ⟨b, hb, hab⟩)
      · exact absurd hab (hne b a)
      · exact hB.injective_right hab ▸ hb
    · exact fun ha => Or.inr ⟨a, ha, rfl⟩
  let U₁ : TopologicalSpace.Opens X.toBordismB.carrier := ⟨Set.range j₁, ho₁⟩
  let U₂ : TopologicalSpace.Opens X.toBordismB.carrier := ⟨Set.range j₂, ho₂⟩
  refine ⟨X, LX, j₁, j₂, hX, hLX, ?_⟩
  rw [← hX.weight_eq_add_of_isEmpty]
  refine ⟨inferInstance, inferInstance, 2, ![U₁, U₂], ![v, v'], ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨isConnected_range hB.continuous_left, isConnected_range hB.continuous_right⟩
  · intro i k hik
    rw [← TopologicalSpace.Opens.coe_disjoint]
    fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hik
  · rw [Set.iUnion_eq_univ_iff]
    intro x
    have hx : x ∈ Set.range j₁ ∪ Set.range j₂ := hB.range_union ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
  · rw [Fin.forall_fin_two]
    exact ⟨exists_isPairValue_range M.toBordismB.orientation X.toBordismB.orientation hsm₁
        hB.injective_left hor₁ U₁ rfl L LX hL₁ hv,
      exists_isPairValue_range N.toBordismB.orientation X.toBordismB.orientation hsm₂
        hB.injective_right hor₂ U₂ rfl K LX hL₂ hv'⟩
  · rw [Fin.prod_univ_two]
    rfl

/-- A value of an open and closed part of a compact manifold `M` is a value of its image under a
smooth injective orientation-preserving map `j` into `M'`, with the part of a framed link of
`M'` whose points `j a` are those with `a` in the link of `M`. -/
theorem exists_isPairValue_image {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M']
    [IsManifold (𝓡∂ (2 + 1)) ∞ M'] [T2Space M] [T2Space M'] [CompactSpace M]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) M) (o' : Manifold.Orientation (𝓡∂ (2 + 1)) M')
    {j : M → M'} (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hinj : Function.Injective j)
    (hor : o.Preserves o' j) {U : TopologicalSpace.Opens M} (hcl : IsClosed (U : Set M))
    {V : TopologicalSpace.Opens M'} (hV : (V : Set M') = j '' (U : Set M))
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M) (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M')
    (hL : ∀ a : M, j a ∈ L' ↔ a ∈ L) {v : ℂ}
    (h : ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) U) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) U),
      oU.Preserves o Subtype.val ∧ (Λ : Set U) = Subtype.val ⁻¹' (L : Set M) ∧
        IsPairValue p A U oU Λ v) :
    ∃ (oV : Manifold.Orientation (𝓡∂ (2 + 1)) V) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) V),
      oV.Preserves o' Subtype.val ∧ (Λ : Set V) = Subtype.val ⁻¹' (L' : Set M') ∧
        IsPairValue p A V oV Λ v := by
  obtain ⟨oU, Λ, hpres, hΛ, hpair⟩ := h
  have : CompactSpace U := isCompact_iff_compactSpace.1 hcl.isCompact
  have hjU : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (j ∘ (Subtype.val : U → M)) :=
    hj.comp contMDiff_subtype_val
  have hor' : oU.Preserves o' (j ∘ (Subtype.val : U → M)) :=
    hor.comp hpres (hj.mdifferentiable (by norm_num))
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
  refine exists_isPairValue_range oU o' hjU (hinj.comp Subtype.val_injective) hor' V ?_ Λ L'
    (fun a => ?_) hpair
  · rw [hV]
    ext x
    simp
  · rw [Function.comp_apply, hL, ← SetLike.mem_coe, ← SetLike.mem_coe, hΛ, Set.mem_preimage]

/-- **Multiplicativity for gluings along surfaces without points.**  If `κ` is not zero, a
gluing of two closed extended 3-manifolds along a surface without points has the product of a
value of the first and a value of the second as a value: its components are the images of the
components of the two, and its weight is the sum of the weights. -/
theorem IsGluedValue.of_isExtendedValue {F S E' : ExtendedSurface}
    {M : ExtendedBordismB F S} {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {N : ExtendedBordismB S E'} {K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier}
    {z z' : ℂ} (h : IsExtendedValue p A M L z) (h' : IsExtendedValue p A N K z')
    (hκ : kappa p A ≠ 0) : IsGluedValue p A M L N K (z * z') := by
  obtain ⟨hF, hS, a, U, v, hconn, hdisj, hcover, hval, rfl⟩ := h
  obtain ⟨-, hE', b, U', v', hconn', hdisj', hcover', hval', rfl⟩ := h'
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing M N
  have hB := hX.toBordism_isGluing
  have hout : ∀ w : M.toBordismB.carrier,
      w ∉ M.toBordismB.outCollar '' {q | q.1.1 0 = 0} := by
    rintro w ⟨q, -, -⟩
    exact isEmptyElim q.2
  have hin : ∀ w : N.toBordismB.carrier,
      w ∉ N.toBordismB.inCollar '' {q | q.1.1 0 = 0} := by
    rintro w ⟨q, -, -⟩
    exact isEmptyElim q.2
  have hsm₁ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ := fun w =>
    (hB.isLocalDiffeomorphAt_left w (hout w)).contMDiffAt
  have hsm₂ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ := fun w =>
    (hB.isLocalDiffeomorphAt_right w (hin w)).contMDiffAt
  have hor₁ : M.toBordismB.orientation.Preserves X.toBordismB.orientation j₁ := fun w =>
    hB.preservesAt_left w (hout w)
  have hor₂ : N.toBordismB.orientation.Preserves X.toBordismB.orientation j₂ := fun w =>
    hB.preservesAt_right w (hin w)
  have hne : ∀ (w₁ : M.toBordismB.carrier) (w₂ : N.toBordismB.carrier), j₁ w₁ ≠ j₂ w₂ := by
    intro w₁ w₂ h
    obtain ⟨y, -, -⟩ := (hB.eq_iff w₁ w₂).1 h
    exact isEmptyElim y
  have hdisjR : Disjoint (Set.range j₁) (Set.range j₂) := by
    rw [Set.disjoint_left]
    rintro x ⟨w₁, rfl⟩ ⟨w₂, h⟩
    exact hne w₁ w₂ h.symm
  have hmem : ∀ x, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂ := fun x =>
    (hB.range_union ▸ Set.mem_univ x : x ∈ Set.range j₁ ∪ Set.range j₂)
  have hclosed : ∀ i, IsClosed (U i : Set M.toBordismB.carrier) := by
    intro i
    have hc : (U i : Set M.toBordismB.carrier)ᶜ = ⋃ k ∈ {k | k ≠ i}, (U k : Set _) := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x :
          x ∈ ⋃ k, (U k : Set M.toBordismB.carrier))
        exact Set.mem_iUnion₂.2 ⟨k, fun hki => hx (hki ▸ hk), hk⟩
      · intro hx hxi
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx
        exact (hdisj k i hk).le_bot (show x ∈ U k ⊓ U i from ⟨hxk, hxi⟩)
    exact ⟨hc ▸ isOpen_biUnion fun k _ => (U k).isOpen⟩
  have hclosed' : ∀ i, IsClosed (U' i : Set N.toBordismB.carrier) := by
    intro i
    have hc : (U' i : Set N.toBordismB.carrier)ᶜ = ⋃ k ∈ {k | k ≠ i}, (U' k : Set _) := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcover'.symm ▸ Set.mem_univ x :
          x ∈ ⋃ k, (U' k : Set N.toBordismB.carrier))
        exact Set.mem_iUnion₂.2 ⟨k, fun hki => hx (hki ▸ hk), hk⟩
      · intro hx hxi
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx
        exact (hdisj' k i hk).le_bot (show x ∈ U' k ⊓ U' i from ⟨hxk, hxi⟩)
    exact ⟨hc ▸ isOpen_biUnion fun k _ => (U' k).isOpen⟩
  have hopen₁ : ∀ i, IsOpen (j₁ '' (U i : Set M.toBordismB.carrier)) := by
    intro i
    have hc : j₁ '' (U i : Set M.toBordismB.carrier) =
        (j₁ '' (U i : Set M.toBordismB.carrier)ᶜ ∪ Set.range j₂)ᶜ := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩ (⟨w', hw', e⟩ | ⟨w', e⟩)
        · exact hw' (hB.injective_left e ▸ hw)
        · exact hne w w' e.symm
      · intro hx
        rcases hmem x with ⟨w, rfl⟩ | hr
        · exact ⟨w, by_contra fun hw => hx (Or.inl ⟨w, hw, rfl⟩), rfl⟩
        · exact absurd (Or.inr hr) hx
    rw [hc]
    exact (((U i).isOpen.isClosed_compl.isCompact.image hB.continuous_left).isClosed.union
      (isCompact_range hB.continuous_right).isClosed).isOpen_compl
  have hopen₂ : ∀ i, IsOpen (j₂ '' (U' i : Set N.toBordismB.carrier)) := by
    intro i
    have hc : j₂ '' (U' i : Set N.toBordismB.carrier) =
        (j₂ '' (U' i : Set N.toBordismB.carrier)ᶜ ∪ Set.range j₁)ᶜ := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩ (⟨w', hw', e⟩ | ⟨w', e⟩)
        · exact hw' (hB.injective_right e ▸ hw)
        · exact hne w' w e
      · intro hx
        rcases hmem x with hl | ⟨w, rfl⟩
        · exact absurd (Or.inr hl) hx
        · exact ⟨w, by_contra fun hw => hx (Or.inl ⟨w, hw, rfl⟩), rfl⟩
    rw [hc]
    exact (((U' i).isOpen.isClosed_compl.isCompact.image hB.continuous_right).isClosed.union
      (isCompact_range hB.continuous_left).isClosed).isOpen_compl
  have hΛ₁ : ((L.map j₁ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
      Set X.toBordismB.carrier) = j₁ '' (L : Set M.toBordismB.carrier) :=
    Skein.FramedLink.coe_map hsm₁ hB.injective_left hor₁ L
  have hΛ₂ : ((K.map j₂ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
      Set X.toBordismB.carrier) = j₂ '' (K : Set N.toBordismB.carrier) :=
    Skein.FramedLink.coe_map hsm₂ hB.injective_right hor₂ K
  obtain ⟨LX, hLX⟩ : ∃ LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
      (LX : Set X.toBordismB.carrier) =
        j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) :=
    ⟨(L.map j₁ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier).union (K.map j₂), by
      rw [Skein.FramedLink.coe_union (by
        rw [hΛ₁, hΛ₂]
        exact hdisjR.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)), hΛ₁, hΛ₂]⟩
  have hL₁ : ∀ w : M.toBordismB.carrier, j₁ w ∈ LX ↔ w ∈ L := by
    intro w
    rw [← SetLike.mem_coe, hLX]
    constructor
    · rintro (⟨u, hu, e⟩ | ⟨u, -, e⟩)
      · exact hB.injective_left e ▸ hu
      · exact absurd e.symm (hne w u)
    · exact fun hw => Or.inl ⟨w, hw, rfl⟩
  have hL₂ : ∀ w : N.toBordismB.carrier, j₂ w ∈ LX ↔ w ∈ K := by
    intro w
    rw [← SetLike.mem_coe, hLX]
    constructor
    · rintro (⟨u, -, e⟩ | ⟨u, hu, e⟩)
      · exact absurd e (hne u w)
      · exact hB.injective_right e ▸ hu
    · exact fun hw => Or.inr ⟨w, hw, rfl⟩
  let W : Fin (a + b) → TopologicalSpace.Opens X.toBordismB.carrier :=
    Fin.append (fun i => ⟨_, hopen₁ i⟩) (fun i => ⟨_, hopen₂ i⟩)
  have hWl : ∀ i, (W (Fin.castAdd b i) : Set X.toBordismB.carrier) =
      j₁ '' (U i : Set M.toBordismB.carrier) := fun i => by
    simp only [W, Fin.append_left]; rfl
  have hWr : ∀ i, (W (Fin.natAdd a i) : Set X.toBordismB.carrier) =
      j₂ '' (U' i : Set N.toBordismB.carrier) := fun i => by
    simp only [W, Fin.append_right]; rfl
  refine ⟨X, LX, j₁, j₂, hX, hLX, hF, hE', a + b, W, Fin.append v v', ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [hWl]
      exact (hconn i).image _ hB.continuous_left.continuousOn
    · rw [hWr]
      exact (hconn' i).image _ hB.continuous_right.continuousOn
  · intro k l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) l <;> intro hkl <;>
      rw [← TopologicalSpace.Opens.coe_disjoint]
    · rw [hWl, hWl]
      exact (TopologicalSpace.Opens.coe_disjoint.2 (hdisj i i' fun e => hkl (e ▸ rfl))).image
        (hB.injective_left.injOn (s := Set.univ)) (Set.subset_univ _) (Set.subset_univ _)
    · rw [hWl, hWr]
      exact hdisjR.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)
    · rw [hWr, hWl]
      exact hdisjR.symm.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)
    · rw [hWr, hWr]
      exact (TopologicalSpace.Opens.coe_disjoint.2 (hdisj' i i' fun e => hkl (e ▸ rfl))).image
        (hB.injective_right.injOn (s := Set.univ)) (Set.subset_univ _) (Set.subset_univ _)
  · refine Set.eq_univ_of_forall fun x => ?_
    rcases hmem x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ w :
        w ∈ ⋃ k, (U k : Set M.toBordismB.carrier))
      exact Set.mem_iUnion.2 ⟨Fin.castAdd b i, hWl i ▸ ⟨w, hi, rfl⟩⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover'.symm ▸ Set.mem_univ w :
        w ∈ ⋃ k, (U' k : Set N.toBordismB.carrier))
      exact Set.mem_iUnion.2 ⟨Fin.natAdd a i, hWr i ▸ ⟨w, hi, rfl⟩⟩
  · intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]
      exact exists_isPairValue_image M.toBordismB.orientation X.toBordismB.orientation hsm₁
        hB.injective_left hor₁ (hclosed i) (hWl i) L LX hL₁ (hval i)
    · rw [Fin.append_right]
      exact exists_isPairValue_image N.toBordismB.orientation X.toBordismB.orientation hsm₂
        hB.injective_right hor₂ (hclosed' i) (hWr i) K LX hL₂ (hval' i)
  · rw [hX.weight_eq_add_of_isEmpty, zpow_add₀ hκ, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring

open AlgebraicTopology in
/-- The 3-sphere of weight `0` is a gluing along the 2-sphere, a surface with points: there is an
extended bordism `B'` of weight `0` from the extended 2-sphere to the empty surface, one side of
the equator of the 3-sphere, such that the reversed bordism and `B'` glue to the 3-sphere of
weight `0`.  The correction term of the weight vanishes, the first cohomology of the 2-sphere
being zero. -/
theorem exists_isGluing_extendedSphere_ball :
    ∃ (B' : ExtendedBordismB extendedTwoSphere ExtendedSurface.empty)
      (j₁ : B'.reverse.toBordismB.carrier → (extendedSphere 0).toBordismB.carrier)
      (j₂ : B'.toBordismB.carrier → (extendedSphere 0).toBordismB.carrier),
      B'.weight = 0 ∧ B'.reverse.IsGluing B' (extendedSphere 0) j₁ j₂ := by
  obtain ⟨B₀, j₁, j₂, h, -⟩ := CGP.UnitBall.exists_isGluing_ball
  have hsub : Subsingleton (singularCohomologyB ℝ extendedTwoSphere.surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨β, hβ, -⟩ := extendedTwoSphere.isLagrangian
  refine ⟨⟨B₀, 0⟩, j₁, j₂, rfl, h, β, hβ, ?_⟩
  rw [Subsingleton.elim (BordismB.pullLagrangian _ _) (BordismB.pushLagrangian _ _),
    LinearMap.BilinForm.maslovIndex_self_outer β hβ.isAlt]
  rfl

end WRT
