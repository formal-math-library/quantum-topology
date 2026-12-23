/-
Linear subdivisions of weights as piecewise-linear homeomorphisms.
-/
import Canon.SpineCalculus.HMoves.Proofs.Carried.Chain

/-!
# Linear subdivisions

Weights are linear over base weights when the base weights are linear in them on every closed
simplex. The weights then give a piecewise-linear homeomorphism of the two complexes, so the two
are joined by a chain of starrings, and related by every equivalence closed under the steps.

## Main results

* `SpineCalculus.exists_plHomeomorph_of_linear`
* `SpineCalculus.IsStepClosed.rel_of_linear`: weights are related to their linear subdivisions.
-/

noncomputable section

open Set Manifold3
open Canon (PLHomeomorph geometricRealization closedSimplex)
open Canon.Stellar (IsComplex Linked Label baseLabel baseFaces labelledFaces verts carrier)

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {U V : Type} [Fintype U] [Fintype V]

/-- The simplices of weights in which every index is a vertex, as an abstract complex. -/
def weightsComplex (W : Weights M U) (hU : ∀ x, {x} ∈ W.faces) : AbstractSimplicialComplex U where
  faces := W.faces
  isRelLowerSet_faces := fun {s} hs =>
    ⟨W.nonempty s hs, fun t hts ht => W.mono s hs t hts ht⟩
  singleton_mem := hU

/-- A point of the realisation is the tuple of weights of a point of the space. -/
theorem exists_point_of_mem_realization (W : Weights M U) (hU : ∀ x, {x} ∈ W.faces)
    {z : U → ℝ} (hz : z ∈ geometricRealization (weightsComplex W hU)) :
    ∃ p, ∀ x, W.weight x p = z x := by
  obtain ⟨s, hs, ⟨hz0, hz1⟩, hzs⟩ := mem_iUnion₂.1 hz
  obtain ⟨p, hp⟩ := W.exists_point s hs z (fun x _ => hz0 x)
    ((Finset.sum_subset (Finset.subset_univ s) fun x _ hx => hzs x hx).trans hz1)
  refine ⟨p, fun x => ?_⟩
  rw [hp x]
  by_cases hx : x ∈ s
  · exact indicator_of_mem (Finset.mem_coe.2 hx) z
  · rw [indicator_of_notMem (mt Finset.mem_coe.1 hx), hzs x hx]

/-- The tuple of weights of a point is in the closed simplex of its carrier. -/
theorem weight_mem_closedSimplex (W : Weights M U) {p : M} {s : Finset U} (hp : W.carrier p ⊆ s) :
    (fun x => W.weight x p) ∈ closedSimplex s :=
  ⟨⟨fun x => W.weight_nonneg x p, Weights.sum_eq_one (Finset.subset_univ _)⟩,
    fun _ hx => Weights.weight_eq_zero fun h => hx (hp h)⟩

/-- **A linear subdivision is a piecewise-linear homeomorphism.** If the base weights are linear
in finer weights on each closed simplex, the linear map of the weights is a piecewise-linear
homeomorphism of the finer complex onto the base. -/
theorem exists_plHomeomorph_of_linear (W : Weights M U) (B : Weights M V)
    (hU : ∀ x, {x} ∈ W.faces) (hV : ∀ v, {v} ∈ B.faces) (pos : U → V → ℝ)
    (hlin : ∀ p v, B.weight v p = ∑ x ∈ W.carrier p, W.weight x p * pos x v) :
    ∃ g : PLHomeomorph (weightsComplex W hU) (weightsComplex B hV),
      ∀ z v, g.toFun z v = ∑ x, z x * pos x v := by
  classical
  let Φ : (U → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun z v => ∑ x, z x * pos x v
      map_add' := fun z z' => funext fun v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c z => funext fun v => by simp [Finset.mul_sum, mul_assoc] }
  have hΦ : ∀ p, Φ (fun x => W.weight x p) = fun v => B.weight v p := fun p => funext fun v => by
    show ∑ x, W.weight x p * pos x v = _
    rw [hlin p v, Finset.sum_subset (Finset.subset_univ (W.carrier p)) fun x _ hx => by
      rw [Weights.weight_eq_zero hx, zero_mul]]
  have hΦ' : ∀ z ∈ geometricRealization (weightsComplex W hU), ∃ p,
      (∀ x, W.weight x p = z x) ∧ Φ z = fun v => B.weight v p := fun z hz => by
    obtain ⟨p, hp⟩ := exists_point_of_mem_realization W hU hz
    refine ⟨p, hp, ?_⟩
    rw [← hΦ p]
    exact congrArg Φ (funext fun x => (hp x).symm)
  have hpos1 : ∀ x, ∑ v, pos x v = 1 := fun x => by
    obtain ⟨q, hq⟩ := exists_carrier_eq W (hU x)
    have hwx : W.weight x q = 1 := by simpa [hq] using W.sum_carrier q
    refine Eq.trans ?_ (Weights.sum_eq_one (Finset.subset_univ (B.carrier q)))
    exact Finset.sum_congr rfl fun v _ => by simp [hlin q v, hq, hwx]
  -- a linear map undoing the map on each simplex
  have hleft : ∀ s ∈ W.faces, ∃ l : (V → ℝ) →ₗ[ℝ] (U → ℝ),
      ∀ z : U → ℝ, (∀ x ∉ s, z x = 0) → l (Φ z) = z := by
    intro s hs
    let ext : (s → ℝ) →ₗ[ℝ] (U → ℝ) :=
      { toFun := fun d x => if hx : x ∈ s then d ⟨x, hx⟩ else 0
        map_add' := fun d d' => funext fun x => by by_cases hx : x ∈ s <;> simp [hx]
        map_smul' := fun c d => funext fun x => by by_cases hx : x ∈ s <;> simp [hx] }
    have hinj : Function.Injective (Φ ∘ₗ ext) := by
      refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
      set D := ext d
      have hDo : ∀ x ∉ s, D x = 0 := fun x hx => dif_neg hx
      have hd' : ∀ v, ∑ x, D x * pos x v = 0 := fun v => congrFun hd v
      have hD0 : ∑ x, D x = 0 := by
        have : ∑ v, ∑ x, D x * pos x v = 0 := Finset.sum_eq_zero fun v _ => hd' v
        rw [Finset.sum_comm] at this
        simpa [← Finset.mul_sum, hpos1] using this
      have hc : (0 : ℝ) < s.card := by exact_mod_cast (W.nonempty s hs).card_pos
      set S := ∑ x, |D x|
      set ε := (s.card : ℝ)⁻¹ / (S + 1)
      have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => abs_nonneg _
      have hε : 0 < ε := by positivity
      have hpt : ∀ δ : ℝ, |δ| = ε → ∃ p, (∀ x ∈ s, W.weight x p = (s.card : ℝ)⁻¹ + δ * D x) ∧
          ∀ v, B.weight v p = ∑ x ∈ s, (s.card : ℝ)⁻¹ * pos x v := by
        intro δ hδ
        have hnn : ∀ x ∈ s, 0 ≤ (s.card : ℝ)⁻¹ + δ * D x := fun x _ => by
          have h1 : |δ * D x| ≤ (s.card : ℝ)⁻¹ := by
            rw [abs_mul, hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : |D x| ≤ S :=
              Finset.single_le_sum (fun k _ => abs_nonneg (D k)) (Finset.mem_univ x)
            linarith
          linarith [neg_abs_le (δ * D x)]
        obtain ⟨p, hp⟩ := W.exists_point s hs _ hnn (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_subset (Finset.subset_univ s)
            fun x _ hx => hDo x hx, hD0, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_inv_cancel₀ hc.ne'])
        refine ⟨p, fun x hx => by rw [hp x, indicator_of_mem (Finset.mem_coe.2 hx)], fun v => ?_⟩
        refine (congrFun (hΦ p) v).symm.trans ?_
        show ∑ x, W.weight x p * pos x v = _
        rw [← Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by
          rw [hp x, indicator_of_notMem (mt Finset.mem_coe.1 hx), zero_mul]]
        calc ∑ x ∈ s, W.weight x p * pos x v
            = ∑ x ∈ s, ((s.card : ℝ)⁻¹ * pos x v + δ * (D x * pos x v)) :=
              Finset.sum_congr rfl fun x hx => by
                rw [hp x, indicator_of_mem (Finset.mem_coe.2 hx)]; ring
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum s (fun x => D x * pos x v), Finset.sum_subset
                (s₁ := s) (f := fun x => D x * pos x v) (Finset.subset_univ s)
                fun x _ hx => by rw [hDo x hx, zero_mul], hd' v, mul_zero, add_zero]
      obtain ⟨p, hp, hpB⟩ := hpt ε (abs_of_pos hε)
      obtain ⟨q, hq, hqB⟩ := hpt (-ε) (by rw [abs_neg, abs_of_pos hε])
      obtain rfl := B.eq_of_weight p q fun v => (hpB v).trans (hqB v).symm
      funext x
      have h := (hp x x.2).symm.trans (hq x x.2)
      have hDx : D x = d x := dif_pos x.2
      rw [hDx] at h
      show d x = 0
      nlinarith
    obtain ⟨l, hl⟩ := (Φ ∘ₗ ext).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
    refine ⟨ext ∘ₗ l, fun z hz => ?_⟩
    have hzext : ext (fun x => z x) = z := funext fun x => by
      by_cases hx : x ∈ s
      · exact dif_pos hx
      · exact (dif_neg hx).trans (hz x hx).symm
    conv_lhs => rw [← hzext]
    show ext ((l ∘ₗ Φ ∘ₗ ext) _) = z
    rw [hl, LinearMap.id_apply, hzext]
  let inv : (V → ℝ) → (U → ℝ) := fun y =>
    if h : ∃ p, ∀ v, B.weight v p = y v then fun x => W.weight x h.choose else 0
  have hinv : ∀ p, inv (fun v => B.weight v p) = fun x => W.weight x p := fun p => by
    have h : ∃ q, ∀ v, B.weight v q = B.weight v p := ⟨p, fun _ => rfl⟩
    simp only [inv, dif_pos h]
    rw [B.eq_of_weight _ _ h.choose_spec]
  have hleftInv : ∀ z ∈ geometricRealization (weightsComplex W hU), inv (Φ z) = z :=
    fun z hz => by
      obtain ⟨p, hp, hp'⟩ := hΦ' z hz
      rw [hp', hinv]
      exact funext hp
  have hfin : Finite W.faces := inferInstance
  choose l hl using fun s : W.faces => hleft s.1 s.2
  refine ⟨{
    toFun := Φ
    invFun := inv
    mapsTo := fun z hz => ?_
    mapsTo_inv := fun y hy => ?_
    leftInvOn := hleftInv
    rightInvOn := fun y hy => ?_
    isPiecewiseAffineOn := Canon.isPiecewiseAffineOn_continuousAffineMap
      (LinearMap.toContinuousLinearMap Φ).toContinuousAffineMap _
    isPiecewiseAffineOn_inv := ?_ }, fun z v => rfl⟩
  · obtain ⟨p, -, hp⟩ := hΦ' z hz
    exact mem_iUnion₂.2 ⟨_, B.carrier_mem p, hp ▸ weight_mem_closedSimplex B subset_rfl⟩
  · obtain ⟨p, hp⟩ := exists_point_of_mem_realization B hV hy
    rw [← funext hp, hinv]
    exact mem_iUnion₂.2 ⟨_, W.carrier_mem p, weight_mem_closedSimplex W subset_rfl⟩
  · obtain ⟨p, hp⟩ := exists_point_of_mem_realization B hV hy
    rw [← funext hp, hinv, hΦ]
  · refine Canon.isPiecewiseAffineOn_of_finite_cover
      (s := fun s : W.faces => Φ '' closedSimplex s.1) (fun s => ?_) (fun y hy => ?_) fun s => ?_
    · refine (IsCompact.image ?_ Φ.continuous_of_finiteDimensional).isClosed
      exact (isCompact_stdSimplex ℝ U).of_isClosed_subset (Canon.isClosed_closedSimplex s.1)
        fun z hz => hz.1
    · obtain ⟨p, hp⟩ := exists_point_of_mem_realization B hV hy
      refine mem_iUnion.2 ⟨⟨_, W.carrier_mem p⟩, fun x => W.weight x p,
        weight_mem_closedSimplex W subset_rfl, ?_⟩
      rw [hΦ, funext hp]
    · refine (Canon.isPiecewiseAffineOn_continuousAffineMap
        (LinearMap.toContinuousLinearMap (l s)).toContinuousAffineMap _).congr ?_
      rintro _ ⟨-, z, hz, rfl⟩
      show inv (Φ z) = l s (Φ z)
      rw [hl s z hz.2, hleftInv z (mem_iUnion₂.2 ⟨s.1, s.2, hz⟩)]

variable [DecidableEq U] [DecidableEq V]

omit [Fintype U] in
/-- The names of the vertices of weights relabel them to weights on the labelled faces. -/
theorem faces_relabel_baseLabel (W : Weights M U) (hU : ∀ x, {x} ∈ W.faces) (g : Label U → U)
    (hg : ∀ s ∈ W.faces, ∀ x ∈ s, g (baseLabel x) = x) :
    (W.relabel baseLabel g hg).faces =
      {s ∈ labelledFaces (weightsComplex W hU) | s.Nonempty} := by
  show Finset.image baseLabel '' W.faces = _
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨mem_image_of_mem _ (Or.inr hr), (W.nonempty r hr).image _⟩
  · rintro ⟨⟨r, rfl | hr, rfl⟩, hne⟩
    · simp at hne
    · exact mem_image_of_mem _ hr

/-- **Weights are related to their linear subdivisions.** An equivalence closed under the steps
relates finite weights to any finer weights in which they are linear on each closed simplex. -/
theorem IsStepClosed.rel_of_linear [T2Space M]
    {R : (Σ U : Type, Weights M U) → (Σ U : Type, Weights M U) → Prop}
    (W : Weights M U) (B : Weights M V) (hR : IsStepClosed B R)
    (hU : ∀ x, {x} ∈ W.faces) (hV : ∀ v, {v} ∈ B.faces) (pos : U → V → ℝ)
    (hlin : ∀ p v, B.weight v p = ∑ x ∈ W.carrier p, W.weight x p * pos x v) :
    R ⟨V, B⟩ ⟨U, W⟩ := by
  classical
  have hB : B.faces.Finite := Set.toFinite _
  have hpos0 : ∀ x v, 0 ≤ pos x v := fun x v => by
    obtain ⟨q, hq⟩ := exists_carrier_eq W (hU x)
    have hwx : W.weight x q = 1 := by simpa [hq] using W.sum_carrier q
    simpa [hlin q v, hq, hwx] using B.weight_nonneg v q
  let car : U → Finset V := fun x => Finset.univ.filter fun v => 0 < pos x v
  have hW : IsExactOver W B car := fun p v => by
    rw [B.mem_carrier, hlin p v, Finset.sum_pos_iff_of_nonneg fun x _ =>
      mul_nonneg (W.weight_nonneg x p) (hpos0 x v)]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    simp [car, W.mem_carrier.1 hx]
  obtain ⟨g, hg⟩ := exists_plHomeomorph_of_linear W B hU hV pos hlin
  obtain ⟨A, e, p, hLA, he, hKA, hp, -, hsupp⟩ := Canon.Stellar.exists_common_subdivision g
  have hW₀ : IsExactOver B B fun v => ({v} : Finset V) := fun q v => by simp
  -- the finer side
  let gU : Label U → U := fun x => x.1.2.choose
  have hgU : ∀ s ∈ W.faces, ∀ x ∈ s, gU (baseLabel x) = x := fun s _ x _ =>
    Finset.mem_singleton.1 (Exists.choose_spec (baseLabel x).1.2)
  set carU : Label U → Finset V := fun y => (carrier y).biUnion car
  have hWU : IsExactOver (W.relabel baseLabel gU hgU) B carU :=
    hW.relabel _ _ _ fun x _ => by simp [carU, Canon.Stellar.carrier_baseLabel]
  have hlinked : Linked carU univ (labelledFaces (weightsComplex W hU)) A := by
    suffices key : ∀ X Y, Linked carrier (baseFaces (weightsComplex W hU)) X Y →
        Linked carU univ X Y from key _ _ hLA
    intro X Y h
    induction h with
    | rel A₁ A₂ h =>
      cases h with
      | edge u v w hA₁ huv hwu hwv hw hcw hc hc' =>
        exact .rel _ _ (.edge u v w hA₁ huv hwu hwv hw
          (by simp only [carU, hcw, Finset.union_biUnion]) (fun _ _ => trivial) fun _ _ => trivial)
      | rename f hA₁ hf hcar hc hc' =>
        exact .rel _ _ (.rename f hA₁ hf (fun x hx => by simp only [carU, hcar x hx])
          (fun _ _ => trivial) fun _ _ => trivial)
    | refl A₁ => exact Linked.refl A₁
    | symm A₁ A₂ _ ih => exact ih.symm
    | trans A₁ A₂ A₃ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨hAfin, hiffU, hrelU⟩ := hR.rel_of_linked hB hlinked
    ((Set.toFinite (baseFaces (weightsComplex W hU))).image _)
  obtain ⟨WA, hWAf, hWA⟩ := hiffU.1 ⟨_, faces_relabel_baseLabel W hU gU hgU, hWU⟩
  have hfinA : WA.faces.Finite := hWAf ▸ hAfin.subset fun s hs => hs.1
  -- the coarser side
  let gV : Label V → V := fun x => x.1.2.choose
  have hgV : ∀ s ∈ B.faces, ∀ v ∈ s, gV (baseLabel v) = v := fun s _ v _ =>
    Finset.mem_singleton.1 (Exists.choose_spec (baseLabel v).1.2)
  have hBV : IsExactOver (B.relabel baseLabel gV hgV) B carrier :=
    hW₀.relabel _ _ _ fun v _ => Canon.Stellar.carrier_baseLabel v
  obtain ⟨-, -, hrelV⟩ := hR.rel_of_linked hB hKA
    ((Set.toFinite (baseFaces (weightsComplex B hV))).image _)
  -- the renaming keeps the carriers
  have hmem : ∀ {x : Label U}, {x} ∈ WA.faces → x ∈ verts A := fun {x} hx =>
    ⟨{x}, (hWAf ▸ hx).1, Finset.mem_singleton_self x⟩
  have hcar : ∀ x, {x} ∈ WA.faces → carrier (e x) = carU x := fun x hx => by
    obtain ⟨h1, h2⟩ := hsupp x (hmem hx)
    have hnn : ∀ w, 0 ≤ p x w := (hp x (hmem hx)).1.1.1
    ext v
    rw [h2 v, hg, Ne, Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg (hnn w) (hpos0 w v)]
    simp only [carU, car, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      h1, true_implies, mul_eq_zero, not_forall, not_or]
    exact exists_congr fun w => and_congr_right fun _ =>
      ⟨fun h => (hpos0 w v).lt_of_ne' h, fun h => h.ne'⟩
  obtain hem | hem := isEmpty_or_nonempty U
  · have hV' : IsEmpty V := ⟨fun v => by
      obtain ⟨q, -⟩ := exists_carrier_eq B (hV v)
      exact hem.elim' (W.carrier_nonempty q).choose⟩
    have hBW : IsExactOver (B.relabel (isEmptyElim : V → U) isEmptyElim
        fun s _ v _ => hV'.elim' v) B car := fun q v => hV'.elim' v
    refine hR.equivalence.trans (hR.relabel hB hW₀ (isEmptyElim : V → U) isEmptyElim
      fun s _ v _ => hV'.elim' v) (hR.rel_of_faces_eq hB (Set.toFinite _) hBW hW ?_)
    ext s
    exact iff_of_false
      (fun ⟨r, hr, _⟩ => hV'.elim' (B.nonempty r hr).choose)
      fun hs => hem.elim' (W.nonempty s hs).choose
  have hne : Nonempty (Label U) := ⟨baseLabel (Classical.arbitrary U)⟩
  let f : Label V → Label U := Function.invFunOn e (verts A)
  have hfe : ∀ s ∈ WA.faces, ∀ x ∈ s, f (e x) = x := fun s hs x hx =>
    he.leftInvOn_invFunOn ⟨s, (hWAf ▸ hs).1, hx⟩
  have hexact : IsExactOver (WA.relabel e f hfe) B carrier := hWA.relabel e f _ hcar
  have hfaces : (WA.relabel e f hfe).faces = {s ∈ Finset.image e '' A | s.Nonempty} := by
    show Finset.image e '' WA.faces = _
    rw [hWAf]
    ext s
    constructor
    · rintro ⟨r, ⟨hr, hne⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hr, hne.image e⟩
    · rintro ⟨⟨r, hr, rfl⟩, hne⟩
      exact ⟨r, ⟨hr, Finset.image_nonempty.1 hne⟩, rfl⟩
  exact hR.equivalence.trans (hR.relabel hB hW₀ baseLabel gV hgV)
    (hR.equivalence.trans (hrelV _ _ (faces_relabel_baseLabel B hV gV hgV) hBV hfaces hexact)
      (hR.equivalence.trans (hR.equivalence.symm (hR.relabel hfinA hWA e f hfe))
        (hR.equivalence.trans
          (hR.equivalence.symm (hrelU _ _ (faces_relabel_baseLabel W hU gU hgU) hWU hWAf hWA))
          (hR.equivalence.symm (hR.relabel (Set.toFinite _) hW baseLabel gU hgU)))))

end SpineCalculus

end
