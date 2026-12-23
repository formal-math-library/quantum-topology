import Canon.Other.Proofs.Lemmas.Topology.GateWords
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Covering
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Polygon schemes with free shifts

When the glued labels of a separated scheme of one polygon shift by the free generators of a free
group, two sheets meet in one arc at most and the sheets make a tree, so the realisation is simply
connected.

## Main results

* `Canon.PolygonScheme.IsSeparated.isSimplyConnected_union_range_pt`
* `Canon.exists_transport_freeGroup`
* `Canon.PolygonScheme.IsSeparated.simplyConnectedSpace`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval
open Path.Homotopic (Quotient)

namespace Canon

/-- Classes of paths along the edges of the Cayley tree of a free group give classes of paths to
all its vertices. -/
theorem exists_transport_freeGroup {X : Type*} [TopologicalSpace X] {J : Type*}
    (m : FreeGroup J → X) (d : ∀ g i, Quotient (m g) (m (g * FreeGroup.of i))) :
    ∃ c : ∀ g, Quotient (m 1) (m g), ∀ g i, c (g * FreeGroup.of i) = (c g).trans (d g i) := by
  let T := Σ g : FreeGroup J, Quotient (m 1) (m g)
  let E : J → T → T := fun i st => ⟨st.1 * FreeGroup.of i, st.2.trans (d st.1 i)⟩
  have hE : ∀ i, Function.Bijective (E i) := fun i => by
    refine ⟨fun st st' h => ?_, fun st => ?_⟩
    · obtain ⟨g, q⟩ := st
      obtain ⟨g', q'⟩ := st'
      obtain rfl : g = g' := mul_right_cancel (congrArg Sigma.fst h)
      have h' : q.trans (d g i) = q'.trans (d g i) := eq_of_heq (Sigma.mk.inj h).2
      have := congrArg (fun r => r.trans (d g i).symm) h'
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] at this
      rw [this]
    · obtain ⟨g, q⟩ := st
      have : ∀ u (e : u * FreeGroup.of i = g), ∃ st, E i st = ⟨g, q⟩ := by
        rintro u rfl
        exact ⟨⟨u, q.trans (d u i).symm⟩, by simp [E]⟩
      exact this (g * (FreeGroup.of i)⁻¹) (inv_mul_cancel_right _ _)
  let ρ : FreeGroup J →* Equiv.Perm T :=
    FreeGroup.lift fun i => (Equiv.ofBijective (E i) (hE i)).symm
  have hfst : ∀ g st, (ρ g st).1 = st.1 * g⁻¹ := fun g => by
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      intro st
      have h := congrArg Sigma.fst ((Equiv.ofBijective (E i) (hE i)).apply_symm_apply st)
      rw [eq_mul_inv_iff_mul_eq, FreeGroup.lift_apply_of]
      exact h
    | inv_of i ih =>
      intro st
      have h := ih ((ρ (FreeGroup.of i))⁻¹ st)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
      rw [map_inv, inv_inv, h, inv_mul_cancel_right]
    | mul x y hx hy =>
      intro st
      rw [map_mul, Equiv.Perm.mul_apply, hx, hy, mul_inv_rev, mul_assoc]
  let st : FreeGroup J → T := fun g => ρ g⁻¹ ⟨1, Quotient.refl _⟩
  have hst : ∀ g, (st g).1 = g := fun g => (hfst g⁻¹ _).trans (by rw [one_mul, inv_inv])
  refine ⟨fun g => (st g).2.cast rfl (congrArg m (hst g).symm), fun g i => ?_⟩
  have key : ∀ (τ τ' : T) (h : τ.1 = g) (h' : τ'.1 = g * FreeGroup.of i), τ' = E i τ →
      τ'.2.cast rfl (congrArg m h'.symm) =
        (τ.2.cast rfl (congrArg m h.symm)).trans (d g i) := by
    rintro ⟨u, q⟩ τ' rfl h' rfl
    simp [E]
  refine key _ _ (hst g) (hst _) ?_
  show ρ (g * FreeGroup.of i)⁻¹ _ = _
  rw [mul_inv_rev, map_mul, map_inv, Equiv.Perm.mul_apply]
  simp only [ρ, FreeGroup.lift_apply_of]
  rfl

/-- A generator of a free group times a generator is not the identity. -/
theorem freeGroup_of_mul_of_ne_one {J : Type*} (i j : J) :
    FreeGroup.of i * FreeGroup.of j ≠ 1 := fun h => by
  simpa using congrArg (fun g : FreeGroup J => Multiplicative.toAdd
    (FreeGroup.lift (fun _ : J => Multiplicative.ofAdd (1 : ℤ)) g)) h

namespace PolygonScheme

section Pair

variable {α G : Type*} [Group G] {P : PolygonScheme Unit α G}

/-- The segment in the disc between two of its points. -/
private def discSegment (u v : closedBall (0 : ℂ) 1) (t : I) : closedBall (0 : ℂ) 1 :=
  ⟨AffineMap.lineMap (u : ℂ) v (t : ℝ), (convex_closedBall 0 1).lineMap_mem u.2 v.2 t.2⟩

namespace IsSeparated

/-- An embedded sheet is simply connected. -/
theorem isSimplyConnected_range_pt (hP : P.IsSeparated)
    (hw : ∀ a ∈ P.word (), flipSide a ∈ P.word () → P.weight a ≠ 1) (g : G) :
    IsSimplyConnected (range (P.pt g ())) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have := (hP.isClosedEmbedding_pt hw g).isEmbedding.toHomeomorph.symm.contractibleSpace
  exact inferInstanceAs (SimplyConnectedSpace (range (P.pt g ())))

omit [Group G] in
/-- A function on the rim side `k` extends to the disc with values in the interval. -/
private theorem exists_retraction (hP : P.IsSeparated) {k : ℕ} {a : α × Bool}
    (hk : P.IsSide () k a) (ha : flipSide a ∈ P.word ()) (f : C(I, I)) :
    ∃ r : C(closedBall (0 : ℂ) 1, I),
      ∀ s : I, r (polygonPoint (P.word ()).length (k + (s : ℝ))) = f s := by
  let e : C(I, closedBall (0 : ℂ) 1) :=
    ⟨fun s => polygonPoint (P.word ()).length (k + (s : ℝ)),
      (continuous_polygonPoint _).comp (by fun_prop)⟩
  have he : IsClosedEmbedding e := e.continuous.isClosedEmbedding fun s s' h =>
    Subtype.ext (hP.side_eq hk hk ha ha s.2 s'.2 h).2.2
  obtain ⟨r, hr⟩ := ContinuousMap.exists_extension he
    (⟨fun s => (f s : ℝ), by fun_prop⟩ : C(I, ℝ))
  refine ⟨⟨fun u => projIcc 0 1 zero_le_one (r u), by fun_prop⟩, fun s => ?_⟩
  have : r (e s) = f s := ContinuousMap.congr_fun hr s
  show projIcc 0 1 zero_le_one (r (e s)) = f s
  rw [this, projIcc_val]

/-- Two sheets glued along one side make a simply connected set. -/
theorem isSimplyConnected_union_range_pt (hP : P.IsSeparated)
    (hw : ∀ a ∈ P.word (), flipSide a ∈ P.word () → P.weight a ≠ 1)
    (hinj : ∀ a ∈ P.word (), flipSide a ∈ P.word () → ∀ b ∈ P.word (), flipSide b ∈ P.word () →
      P.weight a = P.weight b → a = b)
    {k l : ℕ} {a : α × Bool} (hk : P.IsSide () k a) (hl : P.IsSide () l (flipSide a)) (g : G) :
    IsSimplyConnected (range (P.pt g ()) ∪ range (P.pt (g * P.weight a) ())) := by
  have := hP.t2Space
  set h := g * P.weight a
  set n := (P.word ()).length
  set K := range (P.pt g ()) ∪ range (P.pt h ())
  have hne : g ≠ h := fun e => hw a hk.mem hl.mem (mul_eq_left.1 e.symm)
  let Φ : (closedBall (0 : ℂ) 1) ⊕ (closedBall (0 : ℂ) 1) → K :=
    Sum.elim (fun u => ⟨P.pt g () u, Or.inl ⟨u, rfl⟩⟩) fun u => ⟨P.pt h () u, Or.inr ⟨u, rfl⟩⟩
  have hΦ : Continuous Φ := continuous_sumElim.2
    ⟨(P.continuous_pt g ()).subtype_mk _, (P.continuous_pt h ()).subtype_mk _⟩
  have hΦs : Function.Surjective Φ := by
    rintro ⟨x, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩
    exacts [⟨Sum.inl u, rfl⟩, ⟨Sum.inr u, rfl⟩]
  let Ψ : C((I × closedBall (0 : ℂ) 1) ⊕ (I × closedBall (0 : ℂ) 1), I × K) :=
    ⟨Sum.elim (fun p => (p.1, Φ (Sum.inl p.2))) fun p => (p.1, Φ (Sum.inr p.2)),
      continuous_sumElim.2 ⟨continuous_fst.prodMk (hΦ.comp (continuous_inl.comp continuous_snd)),
        continuous_fst.prodMk (hΦ.comp (continuous_inr.comp continuous_snd))⟩⟩
  have hΨ : IsQuotientMap Ψ := Ψ.continuous.isClosedMap.isQuotientMap Ψ.continuous <| by
    rintro ⟨t, x⟩
    obtain ⟨u | u, rfl⟩ := hΦs x
    exacts [⟨Sum.inl (t, u), rfl⟩, ⟨Sum.inr (t, u), rfl⟩]
  -- the two sheets meet exactly in the glued arc
  have hmeet : ∀ u v, Φ (Sum.inl u) = Φ (Sum.inr v) → ∃ s : I,
      u = polygonPoint n (k + (s : ℝ)) ∧ v = polygonPoint n (l + (1 - (s : ℝ))) := fun u v e => by
    rcases hP.pt_eq_pt_iff.1 (Subtype.ext_iff.1 e) with
      ⟨e, -⟩ | ⟨g', ⟨⟩, ⟨⟩, k', l', a', s, hk', hl', hs, hx, hy⟩
    · exact absurd e hne
    obtain rfl : g = g' := congrArg (fun p => p.1.1) hx
    have e' : g * P.weight a = g * P.weight a' := congrArg (fun p => p.1.1) hy
    obtain rfl : a = a' := hinj a hk.mem hl.mem a' hk'.mem hl'.mem (mul_left_cancel e')
    obtain rfl := hP.eq_of_isSide hk hk'
    obtain rfl := hP.eq_of_isSide hl hl'
    exact ⟨⟨s, hs⟩, congrArg (fun p => p.2) hx, congrArg (fun p => p.2) hy⟩
  have glue : ∀ (F₀ F₁ : C(I × closedBall (0 : ℂ) 1, K)),
      (∀ t (s : I), F₀ (t, polygonPoint n (k + (s : ℝ))) = F₁
        (t, polygonPoint n (l + (1 - (s : ℝ))))) →
      ∃ H : C(I × K, K), (∀ t u, H (t, Φ (Sum.inl u)) = F₀ (t, u)) ∧
        ∀ t u, H (t, Φ (Sum.inr u)) = F₁ (t, u) := fun F₀ F₁ hF => by
    let F : C((I × closedBall (0 : ℂ) 1) ⊕ (I × closedBall (0 : ℂ) 1), K) :=
      ⟨Sum.elim F₀ F₁, continuous_sumElim.2 ⟨F₀.continuous, F₁.continuous⟩⟩
    have hfac : Function.FactorsThrough F Ψ := by
      have hinl := hP.injective_pt hw
      rintro (⟨t, u⟩ | ⟨t, u⟩) (⟨t', v⟩ | ⟨t', v⟩) e <;>
        obtain ⟨ht, e⟩ := Prod.ext_iff.1 e <;> obtain rfl : t = t' := ht
      · obtain rfl : u = v := hinl g (Subtype.ext_iff.1 e)
        rfl
      · obtain ⟨s, rfl, rfl⟩ := hmeet u v e
        exact hF t s
      · obtain ⟨s, rfl, rfl⟩ := hmeet v u e.symm
        exact (hF t s).symm
      · obtain rfl : u = v := hinl h (Subtype.ext_iff.1 e)
        rfl
    have hH := fun p => ContinuousMap.congr_fun (hΨ.lift_comp F hfac) p
    exact ⟨hΨ.lift F hfac, fun t u => hH (Sum.inl (t, u)), fun t u => hH (Sum.inr (t, u))⟩
  obtain ⟨r, hr⟩ := hP.exists_retraction hk hl.mem (ContinuousMap.id I)
  obtain ⟨r', hr'⟩ := hP.exists_retraction hl (by rw [flipSide_flipSide]; exact hk.mem)
    ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hr₀ : ∀ s : I, r (polygonPoint n (k + (s : ℝ))) = s := hr
  have hr'' : ∀ s : I, r' (polygonPoint n (l + (1 - (s : ℝ)))) = s := fun s => by
    simpa using hr' (unitInterval.symm s)
  have hΦ₀ : Continuous fun u => Φ (Sum.inl u) := hΦ.comp continuous_inl
  have hΦ₁ : Continuous fun u => Φ (Sum.inr u) := hΦ.comp continuous_inr
  have harc : ∀ s : I, Φ (Sum.inl (polygonPoint n (k + (s : ℝ)))) =
      Φ (Sum.inr (polygonPoint n (l + (1 - (s : ℝ))))) := fun s =>
    Subtype.ext (P.pt_eq_of_isSide (i := ()) (j := ()) hk hl s.2 g)
  obtain ⟨H, hH₀, hH₁⟩ := glue
    ⟨fun p => Φ (Sum.inl (discSegment p.2 (polygonPoint n (k + (r p.2 : ℝ))) p.1)), hΦ₀.comp (by
      unfold discSegment polygonPoint; fun_prop)⟩
    ⟨fun p => Φ (Sum.inr (discSegment p.2 (polygonPoint n (l + (1 - (r' p.2 : ℝ)))) p.1)),
      hΦ₁.comp (by unfold discSegment polygonPoint; fun_prop)⟩
    fun t s => by simpa [discSegment, hr₀, hr''] using harc s
  let slide : I → I → closedBall (0 : ℂ) 1 := fun t s =>
    polygonPoint n (k + ((1 - (t : ℝ)) * s + (t : ℝ) / 2))
  obtain ⟨H', hH'₀, hH'₁⟩ := glue
    ⟨fun p => Φ (Sum.inl (slide p.1 (r p.2))), hΦ₀.comp (by
      simp only [slide]; unfold polygonPoint; fun_prop)⟩
    ⟨fun p => Φ (Sum.inl (slide p.1 (r' p.2))), hΦ₀.comp (by
      simp only [slide]; unfold polygonPoint; fun_prop)⟩
    fun t s => by simp [hr₀, hr'']
  let R : C(K, K) := ⟨fun x => H (1, x), by fun_prop⟩
  have h₁ : (ContinuousMap.id K).Homotopic R := ⟨⟨H, fun x => by
    obtain ⟨u | u, rfl⟩ := hΦs x
    · simp [hH₀, discSegment]
    · simp [hH₁, discSegment], fun x => rfl⟩⟩
  have h₂ : R.Homotopic (ContinuousMap.const K (Φ (Sum.inl (slide 1 0)))) :=
    ⟨⟨H', fun x => by
      obtain ⟨u | u, rfl⟩ := hΦs x
      · simp [R, hH₀, hH'₀, discSegment, slide]
      · simp [R, hH₁, hH'₁, discSegment, slide, harc], fun x => by
      obtain ⟨u | u, rfl⟩ := hΦs x
      · simp [hH'₀, slide]
      · simp [hH'₁, slide]⟩⟩
  have : ContractibleSpace K := (contractible_iff_id_nullhomotopic _).2 ⟨_, h₁.trans h₂⟩
  exact inferInstanceAs (SimplyConnectedSpace K)

end IsSeparated

end Pair

section Free

variable {α J : Type*} {P : PolygonScheme Unit α (FreeGroup J)}

/-- The straight path from the centre of a sheet. -/
private def spoke (P : PolygonScheme Unit α (FreeGroup J)) (g : FreeGroup J)
    (z : closedBall (0 : ℂ) 1) : Path (P.pt g () ⟨0, by simp⟩) (P.pt g () z) :=
  (({ toFun := discSegment ⟨0, by simp⟩ z
      continuous_toFun := by unfold discSegment; fun_prop
      source' := by simp [discSegment]
      target' := by simp [discSegment] } : Path _ z)).map (P.continuous_pt g ())

private theorem range_spoke (g : FreeGroup J) (z : closedBall (0 : ℂ) 1) :
    range (P.spoke g z) ⊆ range (P.pt g ()) :=
  range_comp_subset_range (discSegment ⟨0, by simp⟩ z) (P.pt g ())

variable (e : {x : α // (x, true) ∈ P.word () ∧ (x, false) ∈ P.word ()} ≃ J)
  (hshift : ∀ x, P.shift x.1 = FreeGroup.of (e x))

include hshift

/-- The weight of a glued side is a generator or the inverse of one. -/
private theorem weight_eq {a : α × Bool} (ha : a ∈ P.word ()) (hf : flipSide a ∈ P.word ()) :
    ∃ x, a.1 = x.1 ∧ P.weight a =
      if a.2 then FreeGroup.of (e x) else (FreeGroup.of (e x))⁻¹ := by
  obtain ⟨x, _ | _⟩ := a
  · exact ⟨⟨x, hf, ha⟩, rfl, by simp [weight, hshift ⟨x, hf, ha⟩]⟩
  · exact ⟨⟨x, ha, hf⟩, rfl, by simp [weight, hshift ⟨x, ha, hf⟩]⟩

private theorem weight_ne_one (a : α × Bool) (ha : a ∈ P.word ())
    (hf : flipSide a ∈ P.word ()) : P.weight a ≠ 1 := by
  obtain ⟨x, -, hx⟩ := weight_eq e hshift ha hf
  rw [hx]
  have h1 : FreeGroup.of (e x) ≠ 1 := fun h =>
    freeGroup_of_mul_of_ne_one (e x) (e x) (by rw [h, one_mul])
  split_ifs <;> simp [h1]

private theorem weight_injOn (a : α × Bool) (ha : a ∈ P.word ()) (hfa : flipSide a ∈ P.word ())
    (b : α × Bool) (hb : b ∈ P.word ()) (hfb : flipSide b ∈ P.word ())
    (h : P.weight a = P.weight b) : a = b := by
  obtain ⟨x, hax, hx⟩ := weight_eq e hshift ha hfa
  obtain ⟨y, hby, hy⟩ := weight_eq e hshift hb hfb
  rw [hx, hy] at h
  have hne := freeGroup_of_mul_of_ne_one (J := J)
  obtain ⟨a, sa⟩ := a
  obtain ⟨b, sb⟩ := b
  cases sa <;> cases sb <;>
    simp only [Bool.false_eq_true, if_false, if_true, inv_inj, FreeGroup.of_injective.eq_iff,
      EmbeddingLike.apply_eq_iff_eq] at h
  · exact Prod.ext (hax.trans ((congrArg Subtype.val h).trans hby.symm)) rfl
  · exact absurd (mul_eq_one_iff_inv_eq.2 h) (hne _ _)
  · exact absurd (mul_eq_one_iff_eq_inv.2 h) (hne _ _)
  · exact Prod.ext (hax.trans ((congrArg Subtype.val h).trans hby.symm)) rfl

/-- The realisation with free shifts is simply connected. -/
theorem IsSeparated.simplyConnectedSpace (hP : P.IsSeparated) :
    SimplyConnectedSpace P.Realisation := by
  have hw := weight_ne_one e hshift
  let ctr : FreeGroup J → P.Realisation := fun g => P.pt g () ⟨0, by simp⟩
  let pair : FreeGroup J → J → Set P.Realisation := fun g i =>
    range (P.pt g ()) ∪ range (P.pt (g * FreeGroup.of i) ())
  have hside : ∀ i, ∃ k l a, P.IsSide () k a ∧ P.IsSide () l (flipSide a) ∧
      P.weight a = FreeGroup.of i := fun i => by
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨k, hk⟩ := List.getElem?_of_mem x.2.1
    obtain ⟨l, hl⟩ := List.getElem?_of_mem x.2.2
    exact ⟨k, l, (x.1, true), hk, hl, by simp [weight, hshift]⟩
  have hpair : ∀ g i, IsSimplyConnected (pair g i) := fun g i => by
    obtain ⟨k, l, a, hk, hl, ha⟩ := hside i
    simpa only [pair, ← ha] using
      hP.isSimplyConnected_union_range_pt hw (weight_injOn e hshift) hk hl g
  have hctr : ∀ g, ctr g ∈ range (P.pt g ()) := fun g => ⟨_, rfl⟩
  let edge : ∀ g i, Path (ctr g) (ctr (g * FreeGroup.of i)) := fun g i =>
    ((hpair g i).isPathConnected.joinedIn _ (Or.inl (hctr g)) _ (Or.inr (hctr _))).somePath
  obtain ⟨c, hc⟩ := exists_transport_freeGroup ctr fun g i => Path.Homotopic.Quotient.mk (edge g i)
  let Val : ∀ g z, Quotient (ctr 1) (P.pt g () z) :=
    fun g z => (c g).trans (Path.Homotopic.Quotient.mk (P.spoke g z))
  let Good : Set P.Realisation → FreeGroup J → FreeGroup J → Prop := fun K g u =>
    ∃ d : Path (ctr g) (ctr u), range d ⊆ K ∧ c u = (c g).trans (Path.Homotopic.Quotient.mk d) ∧
      range (P.pt u ()) ⊆ K
  have hgood : ∀ {K g u v z z' x y}, IsSimplyConnected K → Good K g u → Good K g v →
      ∀ (hx : P.pt u () z = x) (hy : P.pt v () z' = y) (p : Path x y), range p ⊆ K →
      ((Val u z).cast rfl hx.symm).trans (Path.Homotopic.Quotient.mk p) = (Val v z').cast rfl
        hy.symm := by
    intro K g u v z z' x y hK hu hv hx hy p hp
    subst hx hy
    obtain ⟨d, hd, hcu, hu⟩ := hu
    obtain ⟨d', hd', hcv, hv⟩ := hv
    simp only [Val, Path.Homotopic.Quotient.cast_rfl_rfl, hcu, hcv,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
    refine congrArg _ (IsSimplyConnected.mk_eq_mk hK _ _ ?_ ?_) <;>
      simp only [Path.trans_range, union_subset_iff]
    exacts [⟨⟨hd, (range_spoke u z).trans hu⟩, hp⟩, ⟨hd', (range_spoke v z').trans hv⟩]
  have hrefl : ∀ {K g}, range (P.pt g ()) ⊆ K → Good K g g := fun hK =>
    ⟨Path.refl _, by simpa using hK (hctr _), by simp, hK⟩
  have star : ∀ x, ∃ U K g, IsOpen U ∧ x ∈ U ∧ U ⊆ K ∧ IsSimplyConnected K ∧
      ∀ p, P.disc p ∈ U → Good K g p.1.1 := fun x => by
    have of_sheets : ∀ (S : Set (FreeGroup J)) (K : Set P.Realisation) (g : FreeGroup J),
        IsSimplyConnected K → (∀ p, P.disc p = x → p.1.1 ∈ S) → (∀ u ∈ S, Good K g u) →
        ∃ U K g, IsOpen U ∧ x ∈ U ∧ U ⊆ K ∧ IsSimplyConnected K ∧
          ∀ p, P.disc p ∈ U → Good K g p.1.1 := fun S K g hK hS hgoodS => by
      have hWo : IsOpen {p : Σ _ : FreeGroup J × Unit, closedBall (0 : ℂ) 1 | p.1.1 ∈ S} :=
        isOpen_sigma_iff.2 fun q => by by_cases h : q.1 ∈ S <;> simp [preimage, h]
      obtain ⟨U, hU, hxU, hUW⟩ := hP.exists_isOpen_fibre hWo hS
      refine ⟨U, K, g, hU, hxU, fun y hy => ?_, hK, fun p hp => hgoodS _ (hUW hp)⟩
      obtain ⟨⟨⟨u, ⟨⟩⟩, z⟩, rfl⟩ := surjective_disc y
      obtain ⟨-, -, -, hu⟩ := hgoodS u (hUW (a := ⟨(u, ()), z⟩) hy)
      exact hu ⟨z, rfl⟩
    obtain ⟨p, hp⟩ := surjective_disc x
    by_cases hq : ∃ q, P.Glue p q
    · obtain ⟨q, hq⟩ := hq
      obtain ⟨g, i, hp', hq'⟩ : ∃ g i, (p.1.1 = g ∨ p.1.1 = g * FreeGroup.of i) ∧
          (q.1.1 = g ∨ q.1.1 = g * FreeGroup.of i) := by
        obtain ⟨u, ⟨⟩, ⟨⟩, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := hq
        obtain ⟨y, -, hy⟩ := weight_eq e hshift hk.mem hl.mem
        simp only [hy]
        split_ifs
        · exact ⟨u, e y, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨u * (FreeGroup.of (e y))⁻¹, e y, Or.inr (inv_mul_cancel_right _ _).symm,
            Or.inl rfl⟩
      refine of_sheets {u | u = g ∨ u = g * FreeGroup.of i} (pair g i) g (hpair g i) ?_ ?_
      · intro r hr
        rcases hP.disc_eq_disc_iff.1 (hp.trans hr.symm) with rfl | h
        exacts [hp', hP.glue_unique hq h ▸ hq']
      · rintro _ (rfl | rfl)
        · exact hrefl subset_union_left
        · exact ⟨edge g i, range_subset_iff.2 (JoinedIn.somePath_mem _), hc g i,
            subset_union_right⟩
    · refine of_sheets {p.1.1} _ p.1.1 (hP.isSimplyConnected_range_pt hw p.1.1) ?_ ?_
      · intro r hr
        rcases hP.disc_eq_disc_iff.1 (hp.trans hr.symm) with rfl | h
        exacts [rfl, absurd ⟨r, h⟩ hq]
      · rintro _ rfl
        exact hrefl subset_rfl
  choose U K g hU hxU hUK hK hUgood using star
  choose rep hrep using surjective_disc (P := P)
  let η : ∀ x, Quotient (ctr 1) x := fun x =>
    (Val (rep x).1.1 (rep x).2).cast rfl (hrep x).symm
  have key : ∀ {x y} (w : Quotient x y), (η x).trans w = η y := fun {x y} w => by
    refine induction_on_gates (U := U) hU (fun z => ⟨z, hxU z⟩) (m := id)
      (M := fun z => {z}) (fun _ => rfl) (fun _ => isPathConnected_singleton _)
      (fun i j z _ hi hj => ⟨z, rfl, singleton_subset_iff.2 ⟨hi, hj⟩⟩)
      (g₀ := x) (P := fun z w => (η x).trans w = η z) (by simp) ?_ w
    intro i z z' p hp hz hz' w hw'
    show (η x).trans (w.trans (Path.Homotopic.Quotient.mk p)) = η z'
    rw [← Path.Homotopic.Quotient.trans_assoc, hw']
    exact hgood (hK i) (hUgood i (rep z) ((hrep z).symm ▸ hz))
      (hUgood i (rep z') ((hrep z').symm ▸ hz')) (hrep z) (hrep z') p (hp.trans (hUK i))
  refine simply_connected_iff_paths_homotopic'.2 ⟨⟨⟨ctr 1⟩, fun x y => ?_⟩, fun {x y} p q => ?_⟩
  · obtain ⟨px, -⟩ := Path.Homotopic.Quotient.mk_surjective (η x)
    obtain ⟨py, -⟩ := Path.Homotopic.Quotient.mk_surjective (η y)
    exact ⟨px.symm.trans py⟩
  · refine Path.Homotopic.Quotient.eq.1 ?_
    have h :=
      congrArg (fun w => (η x).symm.trans w) ((key (Path.Homotopic.Quotient.mk p)).trans
      (key (Path.Homotopic.Quotient.mk q)).symm)
    simpa [← Path.Homotopic.Quotient.trans_assoc] using h

end Free

end PolygonScheme

end Canon
