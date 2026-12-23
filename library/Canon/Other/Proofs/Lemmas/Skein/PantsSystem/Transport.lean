import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.PointedModel
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.FiniteType
import Canon.Other.Proofs.Lemmas.Skein.Curve.SegmentValue
import Canon.Other.Proofs.Lemmas.Skein.Curve.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.CurveValue
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.SectionArc
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# Systems of curves carried from the model to the surface

A surface of finite type contains its pointed model as an open piece, and each compact set of the
piece is fixed by a map of the surface into it. So curves of the model are curves of the surface,
and values on the paths of the model give values on the paths of the surface, which tell that
curves bound no disc and tell apart the smoothings of curves meeting twice.

## Main results

* `Canon.IsPuncturedClosedSurface.exists_pantsSystem_of_model`
-/

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

namespace IsPathValue

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Type*} [Group G]
  {Ψ : ∀ a b : X, Quotient a b → G}

/-- Values pulled back by a map are values. -/
theorem comap (hΨ : IsPathValue Ψ) (m : C(Y, X)) :
    IsPathValue fun a b γ => Ψ (m a) (m b) (Path.Homotopic.Quotient.map γ m) := by
  intro a b c γ δ
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  show Ψ (m a) (m c) ((Path.Homotopic.Quotient.trans (mk γ) (mk δ)).map m) = _
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.Homotopic.Quotient.mk_trans, hΨ, Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.mk_map]

/-- If one period of a periodic curve has value one, so has every period. -/
theorem curveValue_period_eq_one (hΨ : IsPathValue Ψ) {f : C(ℝ, X)} (hf : Periodic f 1)
    (h : curveValue Ψ f 0 1 = 1) (s : ℝ) : curveValue Ψ f s (s + 1) = 1 := by
  rw [← hΨ.curveValue_mul f s 1 (s + 1), ← hΨ.curveValue_mul f s 0 1, h, one_mul,
    show curveValue Ψ f 1 (s + 1) = curveValue Ψ f 0 s from by
      simpa using curveValue_add_period (Ψ := Ψ) f hf 0 s,
    hΨ.curveValue_mul, hΨ.curveValue_self]

/-- Values on paths give a homomorphism of the fundamental group, which takes the value of a
segment to that of the segment of the curve up to the connecting paths. -/
theorem exists_fundamentalGroupHom [PathConnectedSpace X] (hΨ : IsPathValue Ψ)
    (y₀ : (univ : Set X)) :
    ∃ (Θ : FundamentalGroup (univ : Set X) y₀ →* G) (T : X → G), ∀ (f : C(ℝ, X)) a b,
      Θ (segmentValue y₀ f a b) = (T (f a))⁻¹ * curveValue Ψ f b a * T (f b) := by
  have : PathConnectedSpace (univ : Set X) :=
    (Homeomorph.Set.univ X).symm.surjective.pathConnectedSpace
      (Homeomorph.Set.univ X).symm.continuous
  let v : C((univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hΦ : IsPathValue fun a b γ => Ψ (v a) (v b) (Path.Homotopic.Quotient.map γ v) :=
    hΨ.comap v
  let Φ := fun (a b : (univ : Set X)) (γ : Quotient a b) =>
    Ψ (v a) (v b) (Path.Homotopic.Quotient.map γ v)
  let Θ : FundamentalGroup (univ : Set X) y₀ →* G :=
    { toFun := fun x => Φ y₀ y₀ (FundamentalGroup.toPath x)
      map_one' := hΦ.apply_refl y₀
      map_mul' := fun x y => hΦ y₀ y₀ y₀ (FundamentalGroup.toPath y) (FundamentalGroup.toPath x) }
  refine ⟨Θ, fun x => Φ y₀ ⟨x, trivial⟩ (mk (PathConnectedSpace.joined y₀ ⟨x, trivial⟩).somePath),
    fun f a b => ?_⟩
  let F : C(ℝ, (univ : Set X)) := ⟨fun t => ⟨f t, trivial⟩, f.continuous.subtype_mk _⟩
  have hJ : ∀ t, Joined y₀ (F t) := fun t => PathConnectedSpace.joined _ _
  rw [segmentValue_eq ⟨f.continuous.continuousOn,
    fun t _ => ⟨mem_univ _, PathConnectedSpace.joined _ _⟩⟩ F hJ fun t _ => rfl]
  show Φ y₀ y₀ (.trans (mk (hJ b).somePath)
    (.trans (mk ((Path.segment b a).map F.continuous)) (mk (hJ a).somePath.symm))) = _
  refine (hΦ _ _ _ _ _).trans ?_
  refine (congrArg (· * _) ((hΦ _ _ _ _ _).trans (congrArg (· * _)
    ((congrArg (Φ (F a) y₀) (Path.Homotopic.Quotient.mk_symm _)).trans
      (hΦ.apply_symm _))))).trans ?_
  rfl

end IsPathValue

open StandardSurface HandlebodyProfile RegularFunction

/-- **A pants system of the model is one of the surface.** Curves of the standard surface less
chosen points, in general position as asked, with values showing that they bound no disc and that
the smoothings of those meeting twice differ, give such curves on every surface of the same genus
and number of punctures. -/
theorem IsPuncturedClosedSurface.exists_pantsSystem_of_model {g p : ℕ} {F : Type*}
    [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    [T2Space F] (hF : IsPuncturedClosedSurface g p F) (o : ManifoldOrientation (𝓡 2) F)
    {G : Type*} [Group G] {n : ℕ} (U : Opens (Surface g))
    (hU : (U : Set (Surface g)) =
      (Set.range fun j : Fin p => rimPoint g true (markAbscissa g p j))ᶜ)
    (c d : Fin g ⊕ Fin n → SimpleClosedCurve (𝓡 2) (Surface g))
    (hcU : ∀ i, (c i).range ⊆ U) (hdU : ∀ i, (d i).range ⊆ U)
    (hc : Pairwise fun i j => Disjoint (c i).range (c j).range)
    (hcd : ∀ i j, i ≠ j → Disjoint (c i).range (d j).range)
    (honce : ∀ i, (c (.inl i)).IsTransverse (d (.inl i)) ∧
      ((c (.inl i)).range ∩ (d (.inl i)).range).ncard = 1)
    (hcv : ∀ i, ∃ Ψ : ∀ a b : U, Quotient a b → G, IsPathValue Ψ ∧
      ∃ s, curveValue Ψ ((c i).curveIn U (hcU i)) s (s + 1) ≠ 1)
    (hdv : ∀ i, ∃ Ψ : ∀ a b : U, Quotient a b → G, IsPathValue Ψ ∧
      ∃ s, curveValue Ψ ((d (.inl i)).curveIn U (hdU _)) s (s + 1) ≠ 1)
    (htwice : ∀ i, (c (.inr i)).IsTransverse (d (.inr i)) ∧
      ∃ s₀ s₁ t₀ t₁ : ℝ, s₁ ∈ Ioo s₀ (s₀ + 1) ∧ t₁ ∈ Ioo t₀ (t₀ + 1) ∧
        c (.inr i) s₀ = d (.inr i) t₀ ∧ c (.inr i) s₁ = d (.inr i) t₁ ∧
        (c (.inr i)).range ∩ (d (.inr i)).range = {c (.inr i) s₀, c (.inr i) s₁} ∧
        ((c (.inr i)).IsPositiveSide (StandardCollar.orientation g) Skein.Torus.planeOrientation s₀
            ((d (.inr i)).velocity t₀) ↔
          ¬(c (.inr i)).IsPositiveSide (StandardCollar.orientation g) Skein.Torus.planeOrientation
            s₁
            ((d (.inr i)).velocity t₁)) ∧
        ∃ Ψ : ∀ a b : U, Quotient a b → G, IsPathValue Ψ ∧
          let A₁ := curveValue Ψ ((c (.inr i)).curveIn U (hcU _)) s₀ s₁
          let A₂ := curveValue Ψ ((c (.inr i)).curveIn U (hcU _)) s₁ (s₀ + 1)
          let B₁ := curveValue Ψ ((d (.inr i)).curveIn U (hdU _)) t₀ t₁
          let B₂ := curveValue Ψ ((d (.inr i)).curveIn U (hdU _)) t₁ (t₀ + 1)
          let w := B₂ * A₂⁻¹ * B₁⁻¹ * A₁
          let w' := B₁⁻¹ * A₂⁻¹ * B₂ * A₁
          w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹) :
    ∃ c' d' : Fin g ⊕ Fin n → SimpleClosedCurve (𝓡 2) F,
      (Pairwise fun i j => Disjoint (c' i).range (c' j).range) ∧
      (∀ i, ¬(c' i).BoundsDisc) ∧ (∀ i, ¬(d' (.inl i)).BoundsDisc) ∧
      (∀ i j, i ≠ j → Disjoint (c' i).range (d' j).range) ∧
      (∀ i, (c' (.inl i)).IsTransverse (d' (.inl i)) ∧
        ((c' (.inl i)).range ∩ (d' (.inl i)).range).ncard = 1) ∧
      ∀ i, (c' (.inr i)).IsTransverse (d' (.inr i)) ∧
        ∃ s₀ s₁ t₀ t₁ : ℝ, s₁ ∈ Ioo s₀ (s₀ + 1) ∧ t₁ ∈ Ioo t₀ (t₀ + 1) ∧
          c' (.inr i) s₀ = d' (.inr i) t₀ ∧ c' (.inr i) s₁ = d' (.inr i) t₁ ∧
          (c' (.inr i)).range ∩ (d' (.inr i)).range = {c' (.inr i) s₀, c' (.inr i) s₁} ∧
          ((c' (.inr i)).IsPositiveSide o Skein.Torus.planeOrientation s₀
              ((d' (.inr i)).velocity t₀) ↔
            ¬(c' (.inr i)).IsPositiveSide o Skein.Torus.planeOrientation s₁
              ((d' (.inr i)).velocity t₁)) ∧
          ∀ y₀ : (univ : Set F),
            let a₁ := segmentValue y₀ (c' (.inr i)).toFun s₁ s₀
            let a₂ := segmentValue y₀ (c' (.inr i)).toFun (s₀ + 1) s₁
            let b₁ := segmentValue y₀ (d' (.inr i)).toFun t₁ t₀
            let b₂ := segmentValue y₀ (d' (.inr i)).toFun (t₀ + 1) t₁
            let w := b₂ * a₂⁻¹ * b₁⁻¹ * a₁
            let w' := b₁⁻¹ * a₂⁻¹ * b₂ * a₁
            w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹ := by
  have := hF.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hP : Injective fun j : Fin p => rimPoint g true (markAbscissa g p j) := fun j k h => by
    refine injective_markAbscissa (g := g) ?_
    have hb : ∀ l : Fin p, |markAbscissa g p l| ≤ 3 * (g : ℝ) + 2 := fun l => by
      have := markAbscissa_mem (g := g) l
      rw [abs_le]
      constructor <;> linarith [this.1, this.2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    have := congrArg incl h
    rw [incl_rimPoint (hb j), incl_rimPoint (hb k)] at this
    simpa using congrArg (fun x => x 0) this
  obtain ⟨W, j, hjd, hji, hjr, hjo, hret⟩ := exists_pointedModel o hF hP
  have hjU : Set.range j = U := hjr.trans hU.symm
  have hjm : MDifferentiable (𝓡 2) (𝓡 2) j := hjd.mdifferentiable (by simp)
  have hjb : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) j x) := fun x =>
    ((hjd x).mfderivToContinuousLinearEquiv (by simp)).bijective
  -- the curves
  choose C hC using fun i => SimpleClosedCurve.exists_preimage hjd hji (c i) (hjU ▸ hcU i)
  choose D hD using fun i => SimpleClosedCurve.exists_preimage hjd hji (d i) (hjU ▸ hdU i)
  choose c' hc' using fun i => SimpleClosedCurve.exists_curve_val (o := o) W (C i)
  choose d' hd' using fun i => SimpleClosedCurve.exists_curve_val (o := o) W (D i)
  have hcr := fun i => SimpleClosedCurve.range_eq_image fun t => (hC i t).symm
  have hdr := fun i => SimpleClosedCurve.range_eq_image fun t => (hD i t).symm
  have hcr' := fun i => SimpleClosedCurve.range_eq_image (hc' i)
  have hdr' := fun i => SimpleClosedCurve.range_eq_image (hd' i)
  have hdisj : ∀ {A B : SimpleClosedCurve (𝓡 2) W} {a b : SimpleClosedCurve (𝓡 2) (Surface g)}
      {a' b' : SimpleClosedCurve (𝓡 2) F}, a.range = j '' A.range → b.range = j '' B.range →
      a'.range = Subtype.val '' A.range → b'.range = Subtype.val '' B.range →
      Disjoint a.range b.range → Disjoint a'.range b'.range :=
    fun {A B a b a' b'} h₁ h₂ h₃ h₄ h => by
    rw [h₁, h₂, disjoint_image_iff hji] at h
    rw [h₃, h₄, disjoint_image_iff Subtype.val_injective]
    exact h
  have hvb : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : W → F) x) :=
    ManifoldOrientation.bijective_differential_val W
  have hvm : MDifferentiable (𝓡 2) (𝓡 2) (Subtype.val : W → F) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  have htr : ∀ i, (c i).IsTransverse (d i) → (c' i).IsTransverse (d' i) := fun i h =>
    (SimpleClosedCurve.isTransverse_iff_of_bijective_mfderiv hvm Subtype.val_injective hvb (hc' i)
      (hd' i)).2 ((SimpleClosedCurve.isTransverse_iff_of_bijective_mfderiv hjm hji hjb
        (fun t => (hC i t).symm) fun t => (hD i t).symm).1 h)
  -- the values
  set K : Set F := (⋃ i, (c' i).range) ∪ ⋃ i, (d' i).range
  have hK : IsCompact K := (isCompact_iUnion fun i =>
      (c' i).periodic.compact_of_continuous one_ne_zero (c' i).contMDiff_toFun.continuous).union
    (isCompact_iUnion fun i =>
      (d' i).periodic.compact_of_continuous one_ne_zero (d' i).contMDiff_toFun.continuous)
  have hKW : K ⊆ W := union_subset
    (iUnion_subset fun i => (hcr' i).trans_subset (image_subset_iff.2 fun x _ => x.2))
    (iUnion_subset fun i => (hdr' i).trans_subset (image_subset_iff.2 fun x _ => x.2))
  obtain ⟨r, hr⟩ := hret K hK hKW
  let m : C(F, U) := ⟨fun x => ⟨j (r x), hjU.le (mem_range_self _)⟩,
    (hjd.contMDiff.continuous.comp r.continuous).subtype_mk _⟩
  have hm : ∀ (γ : SimpleClosedCurve (𝓡 2) F) (Γ : SimpleClosedCurve (𝓡 2) W)
      (γ₀ : SimpleClosedCurve (𝓡 2) (Surface g)) (h₀ : γ₀.range ⊆ U), γ.range ⊆ K →
      (∀ t, γ t = (Γ t : F)) → (∀ t, j (Γ t) = γ₀ t) →
      m.comp ⟨γ.toFun, γ.contMDiff_toFun.continuous⟩ = γ₀.curveIn U h₀ :=
    fun γ Γ γ₀ h₀ hγ h₁ h₂ => ContinuousMap.ext fun t => Subtype.ext <| by
      show j (r (γ t)) = γ₀ t
      rw [show r (γ t) = Γ t from Subtype.ext ((hr _ (hγ (mem_range_self t))).trans (h₁ t)), h₂]
  have hcK : ∀ i, (c' i).range ⊆ K := fun i =>
    (subset_iUnion (fun i => (c' i).range) i).trans subset_union_left
  have hdK : ∀ i, (d' i).range ⊆ K := fun i =>
    (subset_iUnion (fun i => (d' i).range) i).trans subset_union_right
  have hval : ∀ {Ψ : ∀ a b : U, Quotient a b → G} (f : C(ℝ, F)) a b,
      curveValue (fun x y γ => Ψ (m x) (m y) (Path.Homotopic.Quotient.map γ m)) f a b =
        curveValue Ψ (m.comp f) a b := fun f a b => rfl
  have hess : ∀ (γ : SimpleClosedCurve (𝓡 2) F) (γ₀ : SimpleClosedCurve (𝓡 2) (Surface g))
      (h₀ : γ₀.range ⊆ U), m.comp ⟨γ.toFun, γ.contMDiff_toFun.continuous⟩ = γ₀.curveIn U h₀ →
      (∃ Ψ : ∀ a b : U, Quotient a b → G, IsPathValue Ψ ∧
        ∃ s, curveValue Ψ (γ₀.curveIn U h₀) s (s + 1) ≠ 1) → ¬γ.BoundsDisc := by
    rintro γ γ₀ h₀ hγ ⟨Ψ, hΨ, s, hs⟩ hb
    have y₀ : (univ : Set F) := ⟨γ 0, trivial⟩
    obtain ⟨Θ, T, hΘ⟩ := (hΨ.comap m).exists_fundamentalGroupHom y₀
    have h1 := hΘ ⟨γ.toFun, γ.contMDiff_toFun.continuous⟩ 1 0
    simp only [ContinuousMap.coe_mk, SimpleClosedCurve.segmentValue_eq_one_of_boundsDisc hb,
      map_one, hval, hγ, show γ 1 = γ 0 by simpa using γ.periodic 0] at h1
    refine hs (hΨ.curveValue_period_eq_one (fun t => Subtype.ext (γ₀.periodic t)) ?_ s)
    set x := T (γ 0)
    calc curveValue Ψ (γ₀.curveIn U h₀) 0 1
        = x * (x⁻¹ * curveValue Ψ (γ₀.curveIn U h₀) 0 1 * x) * x⁻¹ := by group
      _ = 1 := by rw [← h1]; group
  refine ⟨c', d', fun i k h => hdisj (hcr i) (hcr k) (hcr' i) (hcr' k) (hc h),
    fun i => hess _ _ (hcU i) (hm _ _ _ _ (hcK i) (hc' i) (hC i)) (hcv i),
    fun i => hess _ _ (hdU _) (hm _ _ _ _ (hdK _) (hd' _) (hD _)) (hdv i),
    fun i k h => hdisj (hcr i) (hdr k) (hcr' i) (hdr' k) (hcd i k h),
    fun i => ⟨htr _ (honce i).1, ?_⟩, fun i => ?_⟩
  · have h1 := (honce i).2
    rw [hcr, hdr, ← image_inter hji, ncard_image_of_injective _ hji] at h1
    rw [hcr', hdr', ← image_inter Subtype.val_injective,
      ncard_image_of_injective _ Subtype.val_injective, h1]
  obtain ⟨ht, s₀, s₁, t₀, t₁, hs, htt, h₀, h₁, hinter, hsign, Ψ, hΨ, hw⟩ := htwice i
  have h₀' : C (.inr i) s₀ = D (.inr i) t₀ := hji (by rw [hC, hD, h₀])
  have h₁' : C (.inr i) s₁ = D (.inr i) t₁ := hji (by rw [hC, hD, h₁])
  refine ⟨htr _ ht, s₀, s₁, t₀, t₁, hs, htt, by rw [hc', hd', h₀'], by rw [hc', hd', h₁'], ?_, ?_,
    fun y₀ => ?_⟩
  · rw [hcr, hdr, ← image_inter hji, ← hC, ← hC, ← image_pair] at hinter
    rw [hcr', hdr', ← image_inter Subtype.val_injective, hji.image_injective hinter, image_pair,
      hc', hc']
  · have key : ∀ s t, C (.inr i) s = D (.inr i) t →
        ((c' (.inr i)).IsPositiveSide o Skein.Torus.planeOrientation s
            ((d' (.inr i)).velocity t) ↔
          (c (.inr i)).IsPositiveSide (StandardCollar.orientation g) Skein.Torus.planeOrientation s
            ((d (.inr i)).velocity t)) := fun s t hst => by
      rw [SimpleClosedCurve.velocity_eq_mfderiv hjm (fun t => (hD _ t).symm),
        SimpleClosedCurve.velocity_eq_mfderiv hvm (hd' _), ← hst,
        SimpleClosedCurve.isPositiveSide_iff_of_isOrientationPreserving hjm hjo
          (fun t => (hC _ t).symm),
        SimpleClosedCurve.isPositiveSide_iff_of_isOrientationPreserving hvm
          (o.isOrientationPreserving_restrict W) (hc' _)]
    rw [key _ _ h₀', key _ _ h₁']
    exact hsign
  -- the words
  obtain ⟨Θ, T, hΘ⟩ := (hΨ.comap m).exists_fundamentalGroupHom y₀
  have hcp : ∀ t, c' (.inr i) (t + 1) = c' (.inr i) t := (c' (.inr i)).periodic
  have hdp : ∀ t, d' (.inr i) (t + 1) = d' (.inr i) t := (d' (.inr i)).periodic
  have hcs := fun a b => hΘ ⟨(c' (.inr i)).toFun, (c' (.inr i)).contMDiff_toFun.continuous⟩ a b
  have hds := fun a b => hΘ ⟨(d' (.inr i)).toFun, (d' (.inr i)).contMDiff_toFun.continuous⟩ a b
  simp only [ContinuousMap.coe_mk, hval, hm _ _ _ (hcU _) (hcK _) (hc' _) (hC _)] at hcs
  simp only [ContinuousMap.coe_mk, hval, hm _ _ _ (hdU _) (hdK _) (hd' _) (hD _)] at hds
  have e₀ : c' (.inr i) s₀ = d' (.inr i) t₀ := by rw [hc', hd', h₀']
  have e₁ : c' (.inr i) s₁ = d' (.inr i) t₁ := by rw [hc', hd', h₁']
  intro a₁ a₂ b₁ b₂ w w'
  obtain ⟨hw₁, hw₂, hw₃, hw₄⟩ := hw
  set x₀ := T (d' (.inr i) t₀)
  let κ : FundamentalGroup (univ : Set F) y₀ →* G := (MulAut.conj x₀).toMonoidHom.comp Θ
  set A₁ := curveValue Ψ ((c (.inr i)).curveIn U (hcU _)) s₀ s₁
  set A₂ := curveValue Ψ ((c (.inr i)).curveIn U (hcU _)) s₁ (s₀ + 1)
  set B₁ := curveValue Ψ ((d (.inr i)).curveIn U (hdU _)) t₀ t₁
  set B₂ := curveValue Ψ ((d (.inr i)).curveIn U (hdU _)) t₁ (t₀ + 1)
  have hκw : κ w = B₂ * A₂⁻¹ * B₁⁻¹ * A₁ := by
    show x₀ * Θ w * x₀⁻¹ = _
    simp only [w, a₁, a₂, b₁, b₂, map_mul, map_inv, hcs, hds, hcp, hdp, e₀, e₁, x₀, A₁, A₂, B₁, B₂]
    group
  have hκw' : κ w' = B₁⁻¹ * A₂⁻¹ * B₂ * A₁ := by
    show x₀ * Θ w' * x₀⁻¹ = _
    simp only [w', a₁, a₂, b₁, b₂, map_mul, map_inv, hcs, hds, hcp, hdp, e₀, e₁, x₀, A₁, A₂, B₁, B₂]
    group
  refine ⟨fun h => hw₁ ?_, fun h => hw₂ ?_, fun h => hw₃ ?_, fun h => hw₄ ?_⟩
  · rw [← hκw, h, map_one]
  · rw [← hκw', h, map_one]
  · rw [← hκw, ← hκw']
    exact κ.map_isConj h
  · rw [← hκw, ← hκw', ← map_inv]
    exact κ.map_isConj h

end Canon

end
