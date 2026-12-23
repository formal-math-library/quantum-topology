/-
Presentations of a manifold glued to itself along pairs of discs off its loops.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Trisection.Proofs.ChainMail.Sum.DiscMove
import Canon.Trisection.Proofs.ChainMail.Sum.Gluing
import Canon.Trisection.Proofs.ChainMail.Sum.Insertion

/-!
# A manifold glued to itself along discs off its loops

A manifold with presented loops glued to itself along `n` pairs of discs off the loops, by a map
that is regular at the loops, is presented with `n` more 1-handles, and the number is multiplied by
the `n`-th power of the dimension: the disc theorem off the loops brings one pair into a small
ball, and the others follow in turn.

## Main results

* `HandleCalculus.IsPairPresentation.of_isGluedBy`: the gluing map does not matter.
* `HandleCalculus.IsPairPresentation.exists_isGluedBy`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Metric
open scoped Manifold ContDiff Topology
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold toSphereThree sphericalDim
  SphereGluingData IsTopologicallyOrientationPreserving standardOrientation)
open Canon.Smoothing (regularSet)

namespace HandleCalculus

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A point off the closed balls goes off the closed balls of the further pairs. -/
theorem mem_interior_induced {ι σ σ₀ τ κ : Type} [Finite σ] [Finite σ₀] [Finite τ] [Finite ι]
    {D : SphereGluingData ι σ} {k : σ₀ → σ} {hk : Injective k} {l : τ → σ} {q : ι → κ}
    {Q : κ → ClosedOrientedManifold 3} {f : ∀ a, (D.part a).carrier → (Q (q a)).carrier}
    (hf : (D.comap k hk).IsGluedBy Q q f) (hl : Injective l) (hdisj : ∀ s t, k s ≠ l t) {a : ι}
    {x : (D.part a).carrier} (hx : x ∈ D.interior a) :
    x ∈ (D.comap k hk).interior a ∧ f a x ∈ (hf.induced hl hdisj).interior (q a) := by
  have hx₀ : x ∈ (D.comap k hk).interior a := fun h => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 h
    obtain ⟨b, v, hv, e⟩ := mem_iUnion.1 hs
    exact hx (mem_iUnion.2 ⟨k s, mem_iUnion.2 ⟨b, v, hv, e⟩⟩)
  refine ⟨hx₀, fun h => ?_⟩
  obtain ⟨t, ht⟩ := mem_iUnion.1 h
  obtain ⟨b, v, hv, e⟩ := mem_iUnion.1 ht
  rw [mem_closedBall_zero_iff] at hv
  rw [hf.induced_discIn hl hdisj t b hv] at e
  have hext : D.discIn (l t) b v ∈ (D.comap k hk).exterior :=
    SphereGluingData.mem_exterior_iff.2 fun s b' w hw e' =>
      hdisj s t (SphereGluingData.eq_of_discIn_eq hv hw.le e').1.symm
  exact hf.gluingMap_ne_of_mem_interior hx₀ hext
    (fun e' => SphereGluingData.notMem_interior_of_eq_discIn hv e'.symm hx) e.symm

/-- The loops of a presentation do not separate the manifold. -/
theorem IsPairPresentation.isPreconnected_compl_loops {Y : ClosedOrientedManifold 3} {m : ℕ}
    {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier} {F K : SpatialFramedLink}
    {e : Fin m ≃ Fin K.numComponents} (h : IsPairPresentation Y T F K e) :
    IsPreconnected (⋃ i, range fun t => (T i t).proj)ᶜ := by
  have hKc := h.isCompact_loops.isClosed
  obtain ⟨hd, τ, ψ, σ, hτ, g, hT⟩ := h
  have := g.connectedSpace
  refine Canon.isPreconnected_compl_of_subset_curves (γ := fun i t => (T i t).proj)
    (s := fun _ => univ) (I := 𝓡 3) (by simp) (fun i t _ => ?_) hKc
    (iUnion_mono fun i => image_univ.superset)
  have he : (fun t => (T i t).proj) = (ψ ∘ toSphereThree) ∘ K.curve (e i) :=
    funext fun t => (congrArg (fun b => b.proj) (hT i t)).symm
  rw [he]
  refine ((g.isLocalDiffeomorphAt_comp_toSphereThree fun hm => disjoint_left.1 hd
    ((image_toFramedLink K).symm ▸ mem_iUnion.2 ⟨e i, t, rfl⟩)
    ((image_toFramedLink F).symm ▸ hm)).contMDiffAt.of_le (by simp)).comp t ?_
  exact ((K.toLink.smooth (e i)).contMDiff.of_le (by simp)).contMDiffAt

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)] [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  {m : ℕ} {F K : SpatialFramedLink} {e : Fin m ≃ Fin K.numComponents}

/-- Two gluings of the same data that are regular at loops off the discs give them the same
presentations. -/
theorem IsPairPresentation.of_isGluedBy {ι σ : Type} [Finite ι] [Finite σ]
    {D : SphereGluingData ι σ}
    {N N' : ClosedOrientedManifold 3} {f : ∀ a, (D.part a).carrier → N.carrier}
    {f' : ∀ a, (D.part a).carrier → N'.carrier} {a : ι}
    {T : Fin m → ℝ → TangentBundle (𝓡 3) (D.part a).carrier}
    (h : D.IsGluedBy (fun _ : Unit => N) (fun _ => ()) f)
    (h' : D.IsGluedBy (fun _ : Unit => N') (fun _ => ()) f')
    (hTi : ∀ i t, (T i t).proj ∈ D.interior a) (hreg : ∀ i t, (T i t).proj ∈ regularSet (f a))
    (hreg' : ∀ i t, (T i t).proj ∈ regularSet (f' a))
    (hP : IsPairPresentation N (fun i t => tangentMap (𝓡 3) (𝓡 3) (f a) (T i t)) F K e) :
    IsPairPresentation N' (fun i t => tangentMap (𝓡 3) (𝓡 3) (f' a) (T i t)) F K e := by
  obtain ⟨φ, hφo, hφ⟩ := IsGluedBy.exists_orientedHomeomorph h h'
  have key := fun i t => tangentMap_tangentMap_of_eventually_comp (e := φ) (b := T i t)
    (hreg i t) (hreg' i t)
    (eventually_of_mem ((D.interior a).isOpen.mem_nhds (hTi i t)) fun x hx => hφ a x hx)
  exact hP.of_homeomorph φ hφo (fun i t => (key i t).1) fun i t => (key i t).2

/-- One pair of discs off the loops, moved onto the pair in a small ball, multiplies the value by
the dimension. -/
private theorem exists_isGluedBy_one {D : SphereGluingData Unit Unit}
    {T : Fin m → ℝ → TangentBundle (𝓡 3) (D.part ()).carrier}
    (hP : IsPairPresentation (D.part ()) T F K e) (hT : ∀ i t, (T i t).proj ∈ D.interior ()) :
    ∃ (N : ClosedOrientedManifold 3) (f : (D.part ()).carrier → N.carrier)
      (J : SpatialFramedLink),
      D.IsGluedBy (fun _ : Unit => N) (fun _ => ()) (fun _ => f) ∧
        (∀ i t, (T i t).proj ∈ regularSet f) ∧
        IsPairPresentation N (fun i t => tangentMap (𝓡 3) (𝓡 3) f (T i t)) J K e ∧
        oneHandleCount J = oneHandleCount F + 1 ∧
        ∀ W : Fin K.numComponents → SimpleClass C → k,
          pairValue k J K W = sphericalDim k C * pairValue k F K W := by
  have : ConnectedSpace (D.part ()).carrier := by
    obtain ⟨-, τ, ψ, σ, -, g, -⟩ := id hP
    exact g.connectedSpace
  obtain ⟨d, hd, ht, hf, hdj, N, f, J, hoff, hfg, hreg, hJ, hcount, hval⟩ :=
    hP.exists_selfPair (k := k) (C := C)
  set A := ⋃ i, range fun t => (T i t).proj
  have hA : IsCompact A := hP.isCompact_loops
  have hD : Disjoint (D.disc () true '' closedBall 0 1) (D.disc () false '' closedBall 0 1) :=
    (disjoint_image_iff (sigma_mk_injective (β := fun a => (D.part a).carrier) (i := ()))).1
      (D.disjoint (i := ((), true)) (j := ((), false)) (by simp))
  have hpw : ∀ {g : Bool → E3 → (D.part ()).carrier},
      Disjoint (g true '' closedBall 0 1) (g false '' closedBall 0 1) →
      Pairwise fun s t => Disjoint (g s '' closedBall 0 1) (g t '' closedBall 0 1) :=
    fun hg => by
      rintro (_ | _) (_ | _) hst
      exacts [absurd rfl hst, hg.symm, hg, absurd rfl hst]
  obtain ⟨φ, hφ, hφd, hφA⟩ := exists_homeomorph_eqOn_discs_off (D.part ()).orientation hA
    hP.isPreconnected_compl_loops d (fun b => D.disc () b) hd (fun b => D.isOpenEmbedding () b)
    (fun
      | true => .inl ⟨ht, D.orientation_true ()⟩
      | false => .inr ⟨hf, D.orientation_false ()⟩)
    (hpw hdj) (hpw hD)
    (fun b => disjoint_left.2 fun x hx hxA => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxA
      exact hoff b i t hx)
    (fun b => disjoint_left.2 fun x ⟨v, hv, hx⟩ hxA => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxA
      exact SphereGluingData.notMem_interior_of_eq_discIn (s := ()) (b := b)
        (mem_closedBall_zero_iff.1 hv) (congrArg (Sigma.mk ()) hx.symm) (hT i t))
  have hev : ∀ i t, f ∘ φ.symm =ᶠ[𝓝 (T i t).proj] f := fun i t => by
    have hx : φ =ᶠ[𝓝 (T i t).proj] id := hφA _ (mem_iUnion.2 ⟨i, t, rfl⟩)
    have hx' : φ.symm (T i t).proj = (T i t).proj :=
      φ.symm_apply_eq.2 hx.self_of_nhds.symm
    filter_upwards [(φ.symm.continuous.tendsto' _ _ hx').eventually hx] with y hy
    exact congrArg f ((φ.apply_symm_apply y).symm.trans hy).symm
  refine ⟨N, f ∘ φ.symm, J, IsGluedBy.precomp (D₂ := D) hfg φ hφ fun _ b v hv =>
    hφd b (mem_closedBall_zero_iff.2 hv), fun i t => (hreg i t).congr_of_eventuallyEq (hev i t),
    ?_, hcount, hval⟩
  rw [show (fun i t => tangentMap (𝓡 3) (𝓡 3) (f ∘ φ.symm) (T i t)) =
    fun i t => tangentMap (𝓡 3) (𝓡 3) f (T i t) from
      funext₂ fun i t => Canon.tangentMap_eq_of_eventuallyEq (hev i t)]
  exact hJ

/-- **Gluing to itself.**  A presented manifold with loops and `n` pairs of discs off them is glued
to itself along them by a map regular at the loops, which are then presented with `n` more
1-handles and the number times the `n`-th power of the dimension. -/
theorem IsPairPresentation.exists_isGluedBy {σ : Type} [Finite σ] {D : SphereGluingData Unit σ}
    {T : Fin m → ℝ → TangentBundle (𝓡 3) (D.part ()).carrier}
    (hP : IsPairPresentation (D.part ()) T F K e) (hT : ∀ i t, (T i t).proj ∈ D.interior ()) :
    ∃ (N : ClosedOrientedManifold 3) (f : (D.part ()).carrier → N.carrier)
      (J : SpatialFramedLink),
      D.IsGluedBy (fun _ : Unit => N) (fun _ => ()) (fun _ => f) ∧
        (∀ i t, (T i t).proj ∈ regularSet f) ∧
        IsPairPresentation N (fun i t => tangentMap (𝓡 3) (𝓡 3) f (T i t)) J K e ∧
        oneHandleCount J = oneHandleCount F + Nat.card σ ∧
        ∀ W : Fin K.numComponents → SimpleClass C → k,
          pairValue k J K W = sphericalDim k C ^ Nat.card σ * pairValue k F K W := by
  classical
  induction hn : Nat.card σ generalizing σ F with
  | zero =>
    have : IsEmpty σ := Finite.card_eq_zero_iff.1 hn
    have hid : ∀ x : (D.part ()).carrier, x ∈ regularSet id := fun x =>
      (Diffeomorph.refl (𝓡 3) (D.part ()).carrier ∞).isLocalDiffeomorph x
    refine ⟨D.part (), id, F, ⟨(continuous_sigma fun _ =>
      continuous_sigmaMk (σ := fun _ : Unit => (D.part ()).carrier) (i := ())).continuousOn,
      fun ⟨⟨⟩, x⟩ _ => ⟨⟨(), x⟩, SphereGluingData.mem_exterior_iff.2 fun s => isEmptyElim s, rfl⟩,
      fun _ _ _ _ => ⟨.inl, fun e => e.resolve_right fun ⟨s, _⟩ => isEmptyElim s⟩,
      fun _ => Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨continuous_subtype_val, fun x =>
          (Canon.isTopologicallyOrientationPreservingAt_restrict_iff (f := id) x).2
            ((Canon.isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
              (Canon.isOrientationPreserving_id _)).at _)⟩⟩, fun i t => hid _, ?_, by simp,
      fun W => by simp⟩
    simpa only [tangentMap_id, id_eq] using hP
  | succ n ih =>
    obtain ⟨s₀⟩ : Nonempty σ := (Nat.card_pos_iff.1 (hn ▸ n.succ_pos)).1
    have hk : Injective fun _ : Unit => s₀ := fun _ _ _ => rfl
    set D₀ := D.comap _ hk
    have hT₀ : ∀ i t, (T i t).proj ∈ D₀.interior () := fun i t hm => by
      obtain ⟨s, hs⟩ := mem_iUnion.1 hm
      obtain ⟨b, v, hv, e⟩ := mem_iUnion.1 hs
      exact hT i t (mem_iUnion.2 ⟨s₀, mem_iUnion.2 ⟨b, v, hv, e⟩⟩)
    obtain ⟨N₁, f₁, J₁, hf₁, hreg₁, hJ₁, hcount₁, hval₁⟩ :=
      exists_isGluedBy_one (k := k) (C := C) (D := D₀) hP hT₀
    let l : {s // s ≠ s₀} → σ := Subtype.val
    have hdisj : ∀ (s : Unit) t, (fun _ : Unit => s₀) s ≠ l t := fun _ t => t.2.symm
    obtain ⟨N, g, J, hg, hregg, hJ, hcount, hvalg⟩ :=
      ih (D := hf₁.induced Subtype.val_injective hdisj) hJ₁
      (fun i t => (mem_interior_induced hf₁ Subtype.val_injective hdisj (hT i t)).2) (by
        rw [show Nat.card {s // s ≠ s₀} = Nat.card σ - 1 by
          have := Fintype.ofFinite σ
          simp, hn, Nat.add_sub_cancel])
    refine ⟨N, g ∘ f₁, J, hf₁.compose (E := hf₁.induced Subtype.val_injective hdisj)
      (fun s => (eq_or_ne s s₀).imp (fun e => ⟨(), e.symm⟩) fun e => ⟨⟨s, e⟩, rfl⟩) hdisj hg
      fun t b _ hv => hf₁.induced_discIn Subtype.val_injective hdisj t b hv,
      fun i t => (hreg₁ i t).comp (g := g) (hg := hregg i t), ?_, by omega,
      fun W => by rw [hvalg, hval₁, pow_succ, mul_assoc]⟩
    rw [show (fun i t => tangentMap (𝓡 3) (𝓡 3) (g ∘ f₁) (T i t)) =
      fun i t => tangentMap (𝓡 3) (𝓡 3) g (tangentMap (𝓡 3) (𝓡 3) f₁ (T i t)) from
        funext₂ fun i t => tangentMap_comp_at _ ((hregg i t).mdifferentiableAt (by simp))
          ((hreg₁ i t).mdifferentiableAt (by simp))]
    exact hJ

end HandleCalculus

end
