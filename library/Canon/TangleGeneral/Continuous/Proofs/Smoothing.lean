import Canon.TangleGeneral.Continuous.Proofs.Follow
import Canon.TangleGeneral.Continuous.Proofs.Heights
import Canon.TangleGeneral.Continuous.Proofs.Transport

/-!
# Smoothing families of labelled tangles

Roomy families of labelled tangles, smooth on some faces, deform to smooth ones without leaving
their coordinates, keeping them over the hyperplanes of these faces: the ends of the intervals
are made smooth by affine changes of time and moves of the inner end points, and then the labels
follow a smoothing along the projections onto its tangent spaces.

## Main results

* `TangleGeneral.Continuous.IsTangFamily.exists_follow_transport`: labels follow a transport of
  tuples.
* `TangleGeneral.Continuous.exists_tangSmoothing_of_smoothIntervals_member`: families with smooth
  intervals, keeping open conditions on points and on members.
* `TangleGeneral.Continuous.exists_tangSmoothing_of_smoothIntervals_good`: families with smooth
  intervals, keeping a local open condition on the labels.
* `TangleGeneral.Continuous.exists_smoothing_of_steps`: smoothing a class of families from its
  smoothing when the intervals are smooth.
* `TangleGeneral.Continuous.exists_tangSmoothing`
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open scoped Topology unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ}

/-- Composing values with a map composes the values member by member. -/
theorem map_memberValues {P Y Z : Type} [TopologicalSpace P] {d m : ℕ} {K' : Fin d → ℕ}
    (W : ParamFamily n d m K' P) (f : Y → Z) (u : W.total → Y) (p : P)
    (e : Canon.Bordism.Ambient d) :
    (memberValues W u p e).map f = memberValues W (fun q ↦ f (u q)) p e := by
  by_cases he : (e, p) ∈ W.total <;> simp [memberValues, he]

/-- The points of the label space of a family form a continuous function on the tuple under it,
and give the values of its labels. -/
theorem IsTangFamily.exists_labelPoints {P : Type} [TopologicalSpace P] {v : P → TangMember π K}
    (hv : IsTangFamily v) {G : ParamFamily n (k + n) 1 K P}
    (hG : G.member = fun s ↦ (v s).base) :
    ∃ pt : G.total → X, Continuous pt ∧
      ∀ s e, ((v s).label e).map (·.1.1) = memberValues G pt s e := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  have hmem : ∀ p : G.total, p.1.1 ∈ (v p.1.2).base.union := fun p ↦
    congrFun hG p.1.2 ▸ ParamFamily.mem_union_member.2 p.2
  refine ⟨fun p ↦ (w ⟨p.1, hmem p⟩).1.1, continuous_fst.comp (continuous_subtype_val.comp
    (hw.comp (continuous_subtype_val.subtype_mk _))), fun s e ↦ ?_⟩
  by_cases he : (e, s) ∈ G.total
  · simp only [memberValues, dif_pos he]
    rw [(hwv ⟨(e, s), hmem ⟨(e, s), he⟩⟩).1]
    rfl
  · simp [memberValues, he, hv.label_eq_none s e fun h ↦
      he (ParamFamily.mem_union_member.1 (congrFun hG s ▸ h))]

/-- **Labels follow a transport of tuples**: they carry the points of the label space along, and
are kept where the transport is trivial. -/
theorem IsTangFamily.exists_follow_transport {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    {v : P → TangMember π K} (hv : IsTangFamily v) {G : ParamFamily n (k + n) 1 K P}
    (hG : G.member = fun s ↦ (v s).base) {pt : G.total → X}
    (hpt : ∀ s e, ((v s).label e).map (·.1.1) = memberValues G pt s e)
    (W : ParamFamily n (k + n) 1 K Q) (hW : ∀ β, IsParamFamilyIn n 0 W.grid (W.part β))
    (ρ : C(W.total, G.total))
    {L : W.total → Canon.Bordism.Ambient (k + n) →L[ℝ] Canon.Bordism.Ambient (k + n)}
    (hL : Continuous fun q : W.total × Canon.Bordism.Ambient (k + n) ↦ L q.1 q.2)
    (hLp : ∀ p : W.total, IsIdempotentElem (L p) ∧
      LinearMap.range (L p).toLinearMap = paramTangent W.total p.1)
    (hLρ : ∀ p : W.total, InjOn (L p) (paramTangent G.total (ρ p).1) ∧
      (paramTangent G.total (ρ p).1).map (L p).toLinearMap = paramTangent W.total p.1) :
    ∃ μ : Q → TangMember π K, IsTangFamily μ ∧ (∀ q, (μ q).base = W.member q) ∧
      (∀ q e, ((μ q).label e).map (·.1.1) = memberValues W (fun p ↦ pt (ρ p)) q e) ∧
      ∀ q s, W.member q = G.member s → (∀ p : W.total, p.1.2 = q → (ρ p).1 = (p.1.1, s) ∧
        EqOn (L p) id (paramTangent G.total (ρ p).1)) → μ q = v s := by
  have hmem : ∀ p : G.total, p.1.1 ∈ (v p.1.2).base.union := fun p ↦
    congrFun hG p.1.2 ▸ ParamFamily.mem_union_member.2 p.2
  let z : totalSet W.member → W.total := fun p ↦ ⟨p.1, ParamFamily.mem_union_member.1 p.2⟩
  have hz : Continuous z := continuous_subtype_val.subtype_mk _
  let ρ' : C(totalSet W.member, totalSet fun s ↦ (v s).base) :=
    ⟨fun p ↦ ⟨(ρ (z p)).1, hmem (ρ (z p))⟩,
      (continuous_subtype_val.comp (ρ.continuous.comp hz)).subtype_mk _⟩
  have htan : ∀ p : totalSet W.member, paramTangent G.total (ρ (z p)).1 =
      Submodule.span ℝ (tangentConeAt ℝ (v (ρ' p).1.2).base.union (ρ' p).1.1) := fun p ↦ by
    rw [G.paramTangent_total_eq_span, congrFun hG]
    rfl
  obtain ⟨μ, hμ, hμb, hlabel, hfix⟩ := hv.exists_follow (b := W.member) ⟨W, rfl⟩
    (fun q e he ↦ by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 he
      exact funext fun j ↦ (hW β).eq_zero (e, q) hβ j (Nat.zero_le j))
    ρ' (L := fun p ↦ L (z p))
    (hL.comp ((hz.comp continuous_fst).prodMk continuous_snd))
    (fun p ↦ ⟨(hLp (z p)).1, (hLp (z p)).2.trans (W.paramTangent_total_eq_span _)⟩)
    fun p ↦ by
      rw [← htan, ← W.paramTangent_total_eq_span]
      exact hLρ (z p)
  refine ⟨μ, hμ, hμb, fun q e ↦ ?_, fun q s hqs hρ ↦ hfix q s (hqs.trans (congrFun hG s)) ?_⟩
  · by_cases he : (e, q) ∈ W.total
    · obtain ⟨z₀, z₁, h₀, h₁, h₀₁⟩ := hlabel ⟨(e, q), ParamFamily.mem_union_member.2 he⟩
      have h := hpt (ρ ⟨(e, q), he⟩).1.2 (ρ ⟨(e, q), he⟩).1.1
      change (v (ρ ⟨(e, q), he⟩).1.2).label (ρ ⟨(e, q), he⟩).1.1 = some z₀ at h₀
      rw [h₀, memberValues, dif_pos (ρ ⟨(e, q), he⟩).2, Option.map_some] at h
      simp only [memberValues, dif_pos he, h₁, Option.map_some, h₀₁]
      exact h
    · rw [hμ.label_eq_none q e fun h ↦ he (ParamFamily.mem_union_member.1 (hμb q ▸ h))]
      simp [memberValues, he]
  · intro p hp
    obtain ⟨hρp, hLe⟩ := hρ (z p) hp
    refine ⟨hρp, ?_⟩
    rwa [htan, show (ρ' p).1 = (p.1.1, s) from hρp] at hLe

/-- A family of labelled tangles with smooth intervals, smooth on some faces, deforms to a smooth
one as in `exists_tangSmoothing_of_smoothIntervals_good`, the condition on points depending also on
the parameter, and keeping a condition on members and their points of the label space which is open
in continuous families with the same intervals that meet the one on points. -/
theorem exists_tangSmoothing_of_smoothIntervals_member (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → TangMember π K) (hv : IsTangFamily v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces n F fun s ↦ (v s).base)
    (hI : ∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j)
    (Good : ExtSimplex l → Set (Canon.Bordism.Ambient (k + n)) →
      Canon.Bordism.Ambient (k + n) → X → Prop)
    (hloc : ∀ s M U e x, IsOpen U → e ∈ U → (Good s (M ∩ U) e x ↔ Good s M e x))
    (hopen : ∀ (P : Type) [TopologicalSpace P]
      (S : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P)), IsFibrewiseSubmanifold n S →
      ∀ u : S → X, Continuous u → ∀ θ : S → ExtSimplex l, Continuous θ → IsOpen {p : S | Good (θ p)
        (inclLinear (k + n) 0 '' {e | (e, p.1.2) ∈ S}) (inclLinear (k + n) 0 p.1.1) (u p)})
    (hgood : ∀ s e z, (v s).label e = some z → Good s (v s).base.union e z.1.1)
    (MC : ExtSimplex l → FamilyMember (k + n) 1 K →
      (Canon.Bordism.Ambient (k + n) → Option X) → Prop)
    (hMC : ∀ (P : Type) [TopologicalSpace P] [TopologicalSpace.MetrizableSpace P]
      [WeaklyLocallyCompactSpace P] [LocallyPathConnectedSpace P]
      (φ : C(P, ExtSimplex l)) (μ : P → TangMember π K), IsTangFamily μ →
      (∀ p, (μ p).base.lo = (v (φ p)).base.lo ∧ (μ p).base.hi = (v (φ p)).base.hi) →
      (∀ p e z, (μ p).label e = some z → Good (φ p) (μ p).base.union e z.1.1) →
        IsOpen {p | MC (φ p) (μ p).base fun e ↦ ((μ p).label e).map (·.1.1)})
    (hMC₀ : ∀ s, MC s (v s).base fun e ↦ ((v s).label e).map (·.1.1)) :
    ∃ W : ExtSimplex l × I → TangMember π K, IsTangFamily W ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun q ↦ (W q).base) ∧
      (∀ q e z, (W q).label e = some z → Good q.1 (W q).base.union e z.1.1) ∧
      (∀ q, MC q.1 (W q).base fun e ↦ ((W q).label e).map (·.1.1)) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨G, hG⟩ : ∃ G : ParamFamily n (k + n) 1 K (ExtSimplex l),
      G.member = fun s ↦ (v s).base := hv.isMemberFamily
  have hN : ∀ β, IsParamFamilyIn n 0 G.grid (G.part β) := fun β ↦ by
    obtain ⟨N, hN⟩ := G.isFamily β
    exact isParamFamilyIn_zero hN fun p hp ↦ hv.fst_eq_zero p.2 p.1
      (congrFun hG p.2 ▸ ParamFamily.mem_union_member.2 (mem_iUnion.2 ⟨β, hp⟩))
  have hI' : ∀ i j, ExtSimplex.IsSmooth (G.grid.lo i j) ∧
      ExtSimplex.IsSmooth (G.grid.hi i j) := fun i j ↦ by
    have h : ∀ s, (G.member s).lo i j = (v s).base.lo i j ∧
        (G.member s).hi i j = (v s).base.hi i j := fun s ↦ by rw [congrFun hG s]; exact ⟨rfl, rfl⟩
    rw [show (G.grid.lo i j : ExtSimplex l → ℝ) = fun s ↦ (v s).base.lo i j from
        funext fun s ↦ (h s).1,
      show (G.grid.hi i j : ExtSimplex l → ℝ) = fun s ↦ (v s).base.hi i j from
        funext fun s ↦ (h s).2]
    exact hI i j
  obtain ⟨pt, hpt, hval⟩ := hv.exists_labelPoints hG
  obtain ⟨W, ρ, L, hWN, hL, hLp, hWgood, hLρ, hp, hWr, hWMC, hρs, hW⟩ :=
    exists_tupleTransport_member G hN F (hG ▸ hr) (hG ▸ hF) hI'
      (fun M e (x : X × ExtSimplex l) ↦ Good x.2 M e x.1) (fun M U e x ↦ hloc x.2 M U e x.1)
      (fun P _ S hS u hu ↦ hopen P S hS _ hu.fst _ hu.snd)
      (fun p ↦ (pt p, p.1.2)) (hpt.prodMk (continuous_snd.comp continuous_subtype_val))
      (fun p ↦ by
        have h := hval p.1.2 p.1.1
        rw [memberValues, dif_pos p.2, Option.map_eq_some_iff] at h
        obtain ⟨z, hz, hzp⟩ := h
        rw [congrFun hG, ← hzp]
        exact hgood _ _ _ hz)
      (fun s μ vals ↦ MC s μ fun e ↦ (vals e).map Prod.fst)
      (fun P _ _ _ _ φ W' hgrid hW' ρ' L' hL' hLp' hLρ' hρs' hgood' ↦ by
        obtain ⟨μ, hμ, hμb, hμl, -⟩ :=
          hv.exists_follow_transport hG hval W' hW' ρ' hL' hLp' hLρ'
        simp only [map_memberValues, ← hμl, ← hμb]
        refine hMC P φ μ hμ (fun p ↦ ?_) fun p e z hz ↦ ?_
        · rw [hμb, ← congrFun hG (φ p)]
          simp only [ParamFamily.member, hgrid]
          exact ⟨rfl, rfl⟩
        · have he : (e, p) ∈ W'.total :=
            ParamFamily.mem_union_member.1 (hμb p ▸ hμ.mem_union hz)
          have hzp : z.1.1 = pt (ρ' ⟨(e, p), he⟩) := by
            have h := hμl p e
            rw [hz, memberValues, dif_pos he] at h
            exact Option.some_injective _ h
          have h := hgood' ⟨(e, p), he⟩
          rw [hμb, hzp]
          rwa [hρs' ⟨(e, p), he⟩] at h)
      fun s ↦ by
        simp only [map_memberValues, ← hval, congrFun hG]
        exact hMC₀ s
  obtain ⟨u, hu, hub, hul, hfix⟩ := hv.exists_follow_transport hG hval W hWN ρ hL hLp hLρ
  have hkeep : ∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) → u (s, t) = v s := fun s t hst ↦
    hfix (s, t) s (hW s t hst).1 (hW s t hst).2
  refine ⟨u, hu, fun s ↦ hkeep s 0 (Or.inl rfl), ?_, ?_, fun q e a ha ↦ ?_, fun q ↦ ?_,
    fun j hj s t hs ↦ hkeep s t (Or.inr ⟨j, hj, hs⟩)⟩
  · simpa only [hub] using hp
  · simpa only [hub] using hWr
  · have he : (e, q) ∈ W.total := ParamFamily.mem_union_member.1 (hub q ▸ hu.mem_union ha)
    have h := hul q e
    rw [ha, memberValues, dif_pos he] at h
    rw [hub q, show a.1.1 = pt (ρ ⟨(e, q), he⟩) from Option.some_injective _ h,
      ← hρs ⟨(e, q), he⟩]
    exact hWgood ⟨(e, q), he⟩
  · have h := hWMC q
    simp only [map_memberValues, ← hul, ← hub] at h
    exact h

/-- A family of labelled tangles with smooth intervals, smooth on some faces, deforms to a smooth
one, keeping it over the hyperplanes of these faces and keeping a local open condition on the
points of the label space. -/
theorem exists_tangSmoothing_of_smoothIntervals_good (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → TangMember π K) (hv : IsTangFamily v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces n F fun s ↦ (v s).base)
    (hI : ∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j)
    (Good : Set (Canon.Bordism.Ambient (k + n)) → Canon.Bordism.Ambient (k + n) → X → Prop)
    (hloc : ∀ M U e x, IsOpen U → e ∈ U → (Good (M ∩ U) e x ↔ Good M e x))
    (hopen : ∀ (P : Type) [TopologicalSpace P]
      (S : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P)), IsFibrewiseSubmanifold n S →
      ∀ u : S → X, Continuous u → IsOpen {p : S | Good
        (inclLinear (k + n) 0 '' {e | (e, p.1.2) ∈ S}) (inclLinear (k + n) 0 p.1.1) (u p)})
    (hgood : ∀ s e z, (v s).label e = some z → Good (v s).base.union e z.1.1) :
    ∃ W : ExtSimplex l × I → TangMember π K, IsTangFamily W ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      (∀ q e z, (W q).label e = some z → Good (W q).base.union e z.1.1) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨W, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ :=
    exists_tangSmoothing_of_smoothIntervals_member F v hv hr hF hI (fun _ ↦ Good) (fun _ ↦ hloc)
      (fun P _ S hS u hu _ _ ↦ hopen P S hS u hu) hgood (fun _ _ _ ↦ True)
      (fun _ _ _ _ _ _ _ _ _ _ ↦ by simp) fun _ ↦ trivial
  exact ⟨W, h₁, h₂, h₃, h₄.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, h₅, h₆⟩

/-- **Smoothing from a step.** A class of families of labelled tangles, stable by pullback,
closed covers, changes of intervals and affine changes of time which move the members as those
of bordisms, smooths as soon as its families with smooth intervals do. -/
theorem exists_smoothing_of_steps (F : Finset (Fin (l + 1)))
    {IsFam : ∀ (Q : Type) [TopologicalSpace Q], (Q → TangMember π K) → Prop}
    (htang : ∀ {Q : Type} [TopologicalSpace Q] {v : Q → TangMember π K},
      IsFam Q v → IsTangFamily v)
    (hcomp : ∀ {Q Q' : Type} [TopologicalSpace Q] [TopologicalSpace Q'] {v : Q → TangMember π K},
      IsFam Q v → ∀ φ : C(Q', Q), IsFam Q' (v ∘ φ))
    (hcover : ∀ {Q ι : Type} [TopologicalSpace Q] [Finite ι] {v : Q → TangMember π K}
      (C : ι → Set Q), (∀ j, IsClosed (C j)) → (∀ x, ∃ j, x ∈ C j) →
      (∀ j, IsFam (C j) fun x ↦ v x) → IsFam Q v)
    (hpart : ∀ {Q : Type} [TopologicalSpace Q] {v : Q → TangMember π K}, IsFam Q v →
      ∀ {b : Q → FamilyMember (k + n) 1 K}, IsMemberFamily n b →
        (∀ s, (b s).part = (v s).base.part) → IsFam Q fun s ↦ ⟨b s, (v s).label⟩)
    (aff : (Fin (k + n) → ℝ) → (Fin (k + n) → ℝ) → TangMember π K → TangMember π K)
    (haff_base : ∀ a b μ, (aff a b μ).base = μ.base.affineTime a b)
    (haff_one : ∀ μ, aff 1 0 μ = μ)
    (haff : ∀ {Q : Type} [TopologicalSpace Q] {v : Q → TangMember π K}, IsFam Q v →
      ∀ a b : C(Q, Fin (k + n) → ℝ), (∀ s i, 0 < a s i) →
        IsFam Q fun s ↦ aff (a s) (b s) (v s))
    (hstep : ∀ v, IsFam (ExtSimplex l) v → IsRoomyFamily (fun s ↦ (v s).base) →
      IsSmoothOnFaces n F (fun s ↦ (v s).base) →
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j) →
      ∃ W : ExtSimplex l × I → TangMember π K, IsFam _ W ∧ (∀ s, W (s, 0) = v s) ∧
        (∃ p : StablePBordTuple n (k + n) 1 K l,
          p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
        IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
        ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s)
    (v : ExtSimplex l → TangMember π K) (hv : IsFam _ v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) :
    ∃ W : ExtSimplex l × I → TangMember π K, IsFam _ W ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF⟩ := exists_smoothOuterEnds (htang hv).isMemberFamily hr hF
  let W₁ : ExtSimplex l × I → TangMember π K := fun q ↦ aff (a q) (b q) (v q.1)
  have hW₁ : IsFam _ W₁ := haff (hcomp hv ⟨Prod.fst, continuous_fst⟩) a b ha
  have h₁0 : ∀ s, W₁ (s, 0) = v s := fun s ↦ by
    change aff (a (s, 0)) (b (s, 0)) (v s) = v s
    rw [(hab0 s).1, (hab0 s).2, haff_one]
  have h₁F : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₁ (s, t) = v s :=
    fun j hj s t hs ↦ by
      change aff (a (s, t)) (b (s, t)) (v s) = v s
      rw [(habF j hj s t hs).1, (habF j hj s t hs).2, haff_one]
  have hF₁ : IsSmoothOnFaces n F fun s ↦ (W₁ (s, 1)).base :=
    IsSmoothOnFaces.congr hF fun j hj s hs ↦ congrArg TangMember.base (h₁F j hj s 1 hs)
  have hv₁ : IsFam _ fun s ↦ W₁ (s, 1) := hcomp hW₁ ⟨fun s ↦ (s, 1), by fun_prop⟩
  obtain ⟨B₂, hB₂, h₂0, h₂r, h₂s, h₂part, h₂F⟩ :=
    exists_smoothInnerEnds (htang hv₁).isMemberFamily
      (show IsRoomyFamily fun s ↦ (W₁ (s, 1)).base by simpa only [W₁, haff_base] using h₁r) hF₁
      (show ∀ i, _ by simpa only [W₁, haff_base] using h₁s)
  let W₂ : ExtSimplex l × I → TangMember π K := fun q ↦ ⟨B₂ q, (W₁ (q.1, 1)).label⟩
  have hW₂ : IsFam _ W₂ := hpart (hcomp hv₁ ⟨Prod.fst, continuous_fst⟩) hB₂ h₂part
  have h₂0' : ∀ s, W₂ (s, 0) = W₁ (s, 1) := fun s ↦ TangMember.ext (h₂0 s) rfl
  have h₂F' : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₂ (s, t) = W₁ (s, 1) :=
    fun j hj s t hs ↦ TangMember.ext (h₂F j hj s t hs) rfl
  have hF₂ : IsSmoothOnFaces n F fun s ↦ (W₂ (s, 1)).base :=
    IsSmoothOnFaces.congr hF₁ fun j hj s hs ↦ congrArg TangMember.base (h₂F' j hj s 1 hs)
  obtain ⟨W₃, hW₃, h₃0, h₃s, h₃r, h₃F⟩ := hstep _
    (hcomp hW₂ ⟨fun s ↦ (s, 1), by fun_prop⟩) h₂r hF₂ h₂s
  have concat : ∀ {U₁ U₂ : ExtSimplex l × I → TangMember π K},
      IsFam _ U₁ → IsFam _ U₂ → (∀ s, U₂ (s, 0) = U₁ (s, 1)) →
      ∃ U : ExtSimplex l × I → TangMember π K, IsFam _ U ∧
        (∀ s, U (s, 0) = U₁ (s, 0)) ∧ (∀ s, U (s, 1) = U₂ (s, 1)) ∧
        ∀ s t, ∃ t', U (s, t) = U₁ (s, t') ∨ U (s, t) = U₂ (s, t') := fun h₁ h₂ h ↦
    exists_concat (IsFam := IsFam) hcomp hcover h₁ h₂ h
  obtain ⟨W₁₂, hW₁₂, h0, h1, hmem⟩ := concat hW₁ hW₂ h₂0'
  obtain ⟨W, hW, hW0, hW1, hWmem⟩ := concat hW₁₂ hW₃ fun s ↦ (h₃0 s).trans (h1 s).symm
  refine ⟨W, hW, fun s ↦ by rw [hW0, h0, h₁0], ?_, ?_, fun j hj s t hs ↦ ?_⟩
  · simpa only [hW1] using h₃s
  · simpa only [hW1] using h₃r
  · have hA : ∀ t, W₁ (s, t) = v s := fun t ↦ h₁F j hj s t hs
    have hB : ∀ t, W₂ (s, t) = v s := fun t ↦ (h₂F' j hj s t hs).trans (hA 1)
    obtain ⟨t', ht' | ht'⟩ := hWmem s t
    · obtain ⟨t'', h | h⟩ := hmem s t'
      · rw [ht', h, hA]
      · rw [ht', h, hB]
    · rw [ht', h₃F j hj s t' hs]
      exact hB 1

/-- Roomy families of labelled tangles, smooth on some faces, deform to smooth ones, keeping
them over the hyperplanes of these faces. -/
theorem exists_tangSmoothing (F : Finset (Fin (l + 1))) (v : ExtSimplex l → TangMember π K)
    (hv : IsTangFamily v) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) :
    ∃ W : ExtSimplex l × I → TangMember π K, IsTangFamily W ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s :=
  exists_smoothing_of_steps F (IsFam := fun _ _ v ↦ IsTangFamily v) id (fun hv φ ↦ hv.comp φ)
    IsTangFamily.of_closedCover (fun hv ↦ hv.congr_part) TangMember.affineTime (fun _ _ _ ↦ rfl)
    TangMember.affineTime_one (fun hv ↦ hv.affineTime)
    (fun v hv hr hF hI ↦ by
      obtain ⟨W, h₁, h₂, h₃, h₄, -, h₅⟩ := exists_tangSmoothing_of_smoothIntervals_good F v hv hr
        hF hI (fun _ _ _ ↦ True) (fun _ _ _ _ _ _ ↦ Iff.rfl)
        (fun _ _ _ _ _ _ ↦ by simp) fun _ _ _ _ ↦ trivial
      exact ⟨W, h₁, h₂, h₃, h₄, h₅⟩)
    v hv hr hF

end TangleGeneral.Continuous
