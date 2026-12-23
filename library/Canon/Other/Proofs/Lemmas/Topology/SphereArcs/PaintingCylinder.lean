import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs.PaintingSquares
import Canon.Other.Proofs.Lemmas.Topology.SquareChain

/-!
# A painted sphere as the frontier of the cylinder

The discs of a painted sphere and its dark squares form a chain of squares. It cannot be twisted,
as the light part has two pieces, so it is the side of a cylinder whose bottom and top are the two
light regions, and the upright segments of all the squares are upright on the cylinder.

## Main results

* `Canon.Sphere2.Painting.exists_cylinder`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.Sphere2.Painting

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The circle as the boundary circle of the plane's unit disc. -/
private def circleRim : Circle ≃ₜ sphere (0 : E2) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    show z ∈ sphere (0 : ℂ) 1 ↔ _
    simp

private theorem flip_flip (d : Bool) (s : I) :
    cond d (σ (cond d (σ s) s)) (cond d (σ s) s) = s := by
  cases d <;> simp

private theorem flip_end (d : Bool) (s : I) :
    (cond d (σ s) s = 0 ∨ cond d (σ s) s = 1) ↔ (s = 0 ∨ s = 1) := by
  cases d
  · rfl
  · rw [cond_true, unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

variable {V E : Type} {P : Painting V E} [Finite V] [Finite E] [Nonempty V]

/-- The two light regions have closures that do not meet, and between them they have the ends of
the squares. -/
private theorem exists_light_regions {X : Set Sphere2} (hnet : P.net ⊆ X) :
    ∃ L : Bool → Set Sphere2, (∀ b, P.IsRegion (L b) ∧ L b ⊆ P.light \ P.dark) ∧ L false ≠ L true ∧
      (∀ y ∈ P.light, ∃ b, y ∈ closure (L b)) ∧
      (∀ b, frontier (L b) ⊆ X ∩ P.light ∧ (frontier (L b)).Nonempty) ∧
      (∀ b, IsPreconnected (frontier (L b))) ∧
      ∀ y, y ∈ frontier (L false) → y ∉ frontier (L true) := by
  obtain ⟨-, -, hL, -, hfr⟩ := P.exists_exact_count
  obtain ⟨L₀, L₁, hne, hL⟩ := Set.ncard_eq_two.1 hL
  have hmem : ∀ b : Bool, P.IsRegion (cond b L₁ L₀) ∧ cond b L₁ L₀ ⊆ P.light \ P.dark := fun b => by
    cases b
    exacts [hL.ge (Or.inl rfl), hL.ge (Or.inr rfl)]
  have hsub : ∀ b : Bool, ∀ y ∈ frontier (cond b L₁ L₀), y ∈ P.net := fun b y hy => by
    rw [(hmem b).1.isOpen.frontier_eq] at hy
    by_contra hn
    obtain ⟨z, hz, hzR⟩ := mem_closure_iff.1 hy.1 _
      P.isClosed_net.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hn)
    exact hy.2 ((P.isRegion_component hn).eq_of_mem (hmem b).1 hz hzR ▸ mem_connectedComponentIn hn)
  refine ⟨fun b => cond b L₁ L₀, hmem, hne, fun y hy => ?_, fun b => ⟨fun y hy =>
    ⟨hnet (hsub b y hy),
    closure_minimal (fun z hz => ((hmem b).2 hz).1) P.isClosed_light (frontier_subset_closure hy)⟩,
    ?_⟩, fun b => (hfr _ (hmem b).1).2, fun y hy hy' => hne (P.eq_of_mem_closure (hmem false).1
      (hmem true).1 (hsub false y hy) (frontier_subset_closure hy) (frontier_subset_closure hy')
      (Or.inr ⟨(hmem false).2, (hmem true).2⟩))⟩
  · obtain ⟨R, hR, hRl, hyR⟩ := P.exists_mem_closure_of_mem_light hy
    rcases hL.le (show R ∈ {R | P.IsRegion R ∧ R ⊆ P.light \ P.dark} from ⟨hR, hRl⟩) with h | h
    · exact ⟨false, h ▸ hyR⟩
    · exact ⟨true, h ▸ hyR⟩
  · refine nonempty_frontier_iff.2 ⟨(hmem b).1.nonempty, fun h => ?_⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    exact (hmem b).1.subset (h.ge (mem_univ _))
      (Or.inl (mem_iUnion.2 ⟨v, mem_range_self ⟨0, by simp⟩⟩))

/-- **The cylinder.** The sphere is the frontier of the cylinder, its bottom and top the light
part, and the upright segments of the discs and dark squares upright on the side. -/
theorem exists_cylinder {κ : V → (I × I ≃ₜ closedBall (0 : E2) 1)} (hκ : P.IsFramed κ) {D : Type}
    [Finite D] (q : D → C(I × I, Sphere2)) (π : V × Bool ≃ D × Bool)
    (hqi : ∀ d, Injective (q d)) (hqd : Pairwise (Disjoint on fun d => range (q d)))
    (hdark : ∀ d z, q d z ∈ P.dark) (hql : ∀ d z, q d z ∈ P.light ↔ z.2 = 0 ∨ z.2 = 1)
    (hqv : ∀ d z v, q d z ∈ range (P.disc v) → z.1 = 0 ∨ z.1 = 1)
    (hqc : ∀ y ∈ P.dark, (∀ v, y ∉ range (P.disc v)) → ∃ d z, q d z = y)
    (hglue : ∀ p : V × Bool, ∃ ε : Bool, ∀ s, q (π p).1 (cond (π p).2 1 0, s) =
      P.disc p.1 (κ p.1 (cond p.2 1 0, cond ε (σ s) s))) :
    ∃ θ : planeDisc × I → Sphere2, ContinuousOn θ cylinderFrontier ∧
      InjOn θ cylinderFrontier ∧ θ '' cylinderFrontier = univ ∧
      (∀ z ∈ cylinderFrontier, θ z ∈ P.light ↔ z.2 = 0 ∨ z.2 = 1) ∧
      (∀ v a, ∃ (x : planeDisc) (d : Bool), ‖x.1‖ = 1 ∧
        ∀ s, P.disc v (κ v (a, s)) = θ (x, cond d (σ s) s)) ∧
      ∀ j a, ∃ (x : planeDisc) (d : Bool), ‖x.1‖ = 1 ∧ ∀ s, q j (a, s) = θ (x, cond d (σ s) s) := by
  classical
  set X : Set Sphere2 := (⋃ v, range (P.disc v)) ∪ ⋃ d, range (q d)
  have hnet : P.net ⊆ X := union_subset subset_union_left (iUnion_subset fun e y hy => by
    by_cases h : ∃ v, y ∈ range (P.disc v)
    · exact Or.inl (mem_iUnion.2 h)
    · push Not at h
      obtain ⟨d, z, hz⟩ := hqc y (P.dark_inter_light.ge (mem_iUnion.2 ⟨e, hy⟩)).1 h
      exact Or.inr (mem_iUnion.2 ⟨d, z, hz⟩))
  have hXp : IsPreconnected X := by
    obtain ⟨-, -, -, hnp, -⟩ := P.exists_exact_count
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h₀ : P.disc v₀ ⟨0, by simp⟩ ∈ P.net := Or.inl (mem_iUnion.2 ⟨v₀, mem_range_self _⟩)
    have : X = ⋃ o : Option D, P.net ∪ o.elim ∅ fun d => range (q d) := by
      refine subset_antisymm (union_subset ?_ ?_) (iUnion_subset fun o => union_subset hnet ?_)
      · exact (subset_union_left.trans subset_union_left).trans
          (subset_iUnion (fun o : Option D => P.net ∪ o.elim ∅ fun d => range (q d)) none)
      · exact iUnion_subset fun d => subset_union_right.trans
          (subset_iUnion (fun o : Option D => P.net ∪ o.elim ∅ fun d => range (q d)) (some d))
      · cases o
        exacts [empty_subset _, (subset_iUnion (fun d => range (q d)) _).trans subset_union_right]
    rw [this]
    refine isPreconnected_iUnion ⟨_, mem_iInter.2 fun o => Or.inl h₀⟩ fun o => ?_
    cases o with
    | none => simpa using hnp
    | some d =>
      obtain ⟨ε, hε⟩ := hglue (π.symm (d, false))
      rw [π.apply_symm_apply] at hε
      exact hnp.union _ (Or.inl (mem_iUnion.2 ⟨_, mem_range_self _⟩))
        ⟨_, hε 0⟩ (isPreconnected_range (q d).continuous)
  have : PreconnectedSpace X := Subtype.preconnectedSpace hXp
  have : Nonempty X :=
    let ⟨v⟩ := ‹Nonempty V›; ⟨⟨_, Or.inl (mem_iUnion.2 ⟨v, mem_range_self ⟨0, by simp⟩⟩)⟩⟩
  have : ConnectedSpace X := { toNonempty := inferInstance }
  let φ : V ⊕ D → C(I × I, X) := Sum.elim
    (fun v => ⟨fun z => ⟨P.disc v (κ v z), Or.inl (mem_iUnion.2 ⟨v, mem_range_self _⟩)⟩,
      ((P.disc v).continuous.comp (κ v).continuous).subtype_mk _⟩)
    (fun d => ⟨fun z => ⟨q d z, Or.inr (mem_iUnion.2 ⟨d, mem_range_self _⟩)⟩,
      (q d).continuous.subtype_mk _⟩)
  let μ : Equiv.Perm ((V ⊕ D) × Bool) :=
    (Equiv.sumProdDistrib V D Bool).trans ((Equiv.sumCongr π π.symm).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumProdDistrib V D Bool).symm))
  have hμl : ∀ v b, μ (Sum.inl v, b) = (Sum.inr (π (v, b)).1, (π (v, b)).2) := fun _ _ => rfl
  have hμr : ∀ d b, μ (Sum.inr d, b) = (Sum.inl (π.symm (d, b)).1, (π.symm (d, b)).2) :=
    fun _ _ => rfl
  have hcases : ∀ i j z z', φ i z = φ j z' → (i = j ∧ z = z') ∨
      ∃ b b' : Bool, z.1 = cond b 1 0 ∧ μ (i, b) = (j, b') ∧ z'.1 = cond b' 1 0 := by
    have hside : ∀ d z' v z, q d z' = P.disc v (κ v z) → ∃ b c : Bool, z'.1 = cond c 1 0 ∧
        π (v, b) = (d, c) ∧ z.1 = cond b 1 0 := fun d z' v z h => by
      obtain ⟨c, hc⟩ : ∃ c : Bool, z'.1 = cond c 1 0 := by
        rcases hqv d z' v ⟨κ v z, h.symm⟩ with h | h
        exacts [⟨false, h⟩, ⟨true, h⟩]
      obtain ⟨ε, hε⟩ := hglue (π.symm (d, c))
      rw [π.apply_symm_apply] at hε
      have h' := (hε z'.2).symm.trans ((congrArg (q d) (Prod.ext hc rfl :
        z' = (cond c 1 0, z'.2))).symm.trans h)
      have hv : (π.symm (d, c)).1 = v := P.disjoint_disc.eq fun hd =>
        hd.ne_of_mem (mem_range_self _) (mem_range_self _) h'
      subst hv
      exact ⟨_, c, hc, π.apply_symm_apply _,
        congrArg Prod.fst ((κ _).injective (P.injective_disc _ h')).symm⟩
    rintro (v | d) (v' | d') z z' h <;> have h := congrArg Subtype.val h
    · obtain rfl : v = v' := P.disjoint_disc.eq fun hd =>
        hd.ne_of_mem (mem_range_self (κ v z)) (mem_range_self (κ v' z')) h
      exact Or.inl ⟨rfl, (κ v).injective (P.injective_disc v h)⟩
    · obtain ⟨b, c, hc, hπ, hb⟩ := hside d' z' v z h.symm
      exact Or.inr ⟨b, c, hb, by rw [hμl, hπ], hc⟩
    · obtain ⟨b, c, hc, hπ, hb⟩ := hside d z v' z' h
      exact Or.inr ⟨c, b, hc, by rw [hμr, ← hπ, π.symm_apply_apply], hb⟩
    · obtain rfl : d = d' := hqd.eq fun hd =>
        hd.ne_of_mem (mem_range_self z) (mem_range_self z') h
      exact Or.inl ⟨rfl, hqi d h⟩
  have hlight : ∀ i z, (φ i z : Sphere2) ∈ P.light ↔ z.2 = 0 ∨ z.2 = 1 := by
    rintro (v | d) z
    exacts [hκ.mem_light_iff v z, hql d z]
  have hcover : ∀ x, ∃ i z, φ i z = x := by
    rintro ⟨x, hx⟩
    rcases hx with hx | hx
    · obtain ⟨v, p, hp⟩ := mem_iUnion.1 hx
      exact ⟨Sum.inl v, (κ v).symm p, Subtype.ext (by simpa [φ] using hp)⟩
    · obtain ⟨d, z, hz⟩ := mem_iUnion.1 hx
      exact ⟨Sum.inr d, z, Subtype.ext hz⟩
  obtain ⟨L, hL, hLne, hLcov, hLfr, hLpre, hLdis⟩ := exists_light_regions hnet
  have hends : ∀ y ∈ X ∩ P.light, ∃ b, y ∈ frontier (L b) := fun y hy => by
    obtain ⟨b, hb⟩ := hLcov y hy.2
    refine ⟨b, (hL b).1.isOpen.frontier_eq ▸ ⟨hb, fun hyL => ?_⟩⟩
    rcases hy.1 with h | h
    · exact (hL b).1.subset hyL (Or.inl h)
    · obtain ⟨d, z, rfl⟩ := mem_iUnion.1 h
      exact ((hL b).2 hyL).2 (hdark d z)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Circle × I ≃ₜ X, ∀ i x, ∃ (θ : Circle) (d : Bool), ∀ s,
      φ i (x, s) = Φ (θ, cond d (σ s) s) := by
    refine (exists_cylinder_or_twistedStrip φ ?_ hcover μ ?_ ?_ ?_ hcases).resolve_right ?_
    · rintro (v | d) z z' h
      exacts [(κ v).injective (P.injective_disc v (congrArg Subtype.val h)),
        hqi d (congrArg Subtype.val h)]
    · rintro ⟨v | d, b⟩ <;> simp [hμl, hμr]
    · rintro ⟨v | d, b⟩ <;> simp [hμl, hμr]
    · rintro ⟨v | d, b⟩
      · obtain ⟨ε, hε⟩ := hglue (v, b)
        refine ⟨ε, fun s => Subtype.ext ?_⟩
        have := hε (cond ε (σ s) s)
        rw [flip_flip] at this
        exact this.symm
      · obtain ⟨ε, hε⟩ := hglue (π.symm (d, b))
        rw [π.apply_symm_apply] at hε
        exact ⟨ε, fun s => Subtype.ext (hε s)⟩
    -- the ends of a twisted strip would be connected
    rintro ⟨T, hTs, -, hT, hTf⟩
    have hTl : ∀ p, (T p : Sphere2) ∈ P.light ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
      obtain ⟨i, ⟨x, s⟩, hz⟩ := hcover (T p)
      obtain ⟨t, d, htd⟩ := hTf i x
      rw [← hz, hlight, ← flip_end d s]
      obtain ⟨k, -, hk⟩ := (hT _ _).1 ((htd s).symm.trans hz)
      rw [hk]
      split_ifs
      · rfl
      · rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
    have hpre : IsPreconnected ((fun x : ℝ => (T (x, 0) : Sphere2)) '' univ) :=
      isPreconnected_univ.image _ (by fun_prop)
    have hall : ∀ y ∈ X ∩ P.light, y ∈ (fun x : ℝ => (T (x, 0) : Sphere2)) '' univ := by
      rintro y ⟨hyX, hyl⟩
      obtain ⟨⟨x, s⟩, hp⟩ := hTs ⟨y, hyX⟩
      rcases (hTl (x, s)).1 (by rw [hp]; exact hyl) with h | h <;> dsimp only at h <;> subst h
      · exact ⟨x, trivial, congrArg Subtype.val hp⟩
      · refine ⟨x + 1, trivial, congrArg Subtype.val (((hT _ _).2 ⟨1, ?_, ?_⟩).symm.trans hp)⟩
        · simp
        · simp
    obtain ⟨y₀, hy₀⟩ := (hLfr false).2
    obtain ⟨y₁, hy₁⟩ := (hLfr true).2
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre (frontier (L false))
      (frontier (L true)) isClosed_frontier isClosed_frontier (by
        rintro _ ⟨x, -, rfl⟩
        obtain ⟨b, hb⟩ := hends (T (x, 0) : Sphere2) ⟨(T (x, 0)).2, (hTl _).2 (Or.inl rfl)⟩
        cases b
        exacts [Or.inl hb, Or.inr hb])
      (eq_empty_of_forall_notMem fun y hy => hLdis y hy.2.1 hy.2.2) with h | h
    · exact hLdis y₁ (h (hall y₁ ((hLfr true).1 hy₁))) hy₁
    · exact hLdis y₀ hy₀ (h (hall y₀ ((hLfr false).1 hy₀)))
  have hΦl : ∀ p, (Φ p : Sphere2) ∈ P.light ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
    obtain ⟨i, ⟨x, s⟩, hz⟩ := hcover (Φ p)
    obtain ⟨t, d, htd⟩ := hΦ i x
    rw [← hz, hlight, ← flip_end d s, ← Φ.injective ((htd s).symm.trans hz)]
  -- the two circles are the frontiers of the light regions
  let c : Bool → Set Sphere2 := fun b => range fun u => (Φ (u, cond b 1 0) : Sphere2)
  have hc : ∀ b, IsClosed (c b) := fun b => (isCompact_range (by fun_prop)).isClosed
  have hcsub : ∀ b, c b ⊆ X ∩ P.light := fun b => range_subset_iff.2 fun u =>
    ⟨(Φ _).2, (hΦl _).2 (by cases b <;> simp)⟩
  have hccov : X ∩ P.light ⊆ c false ∪ c true := by
    rintro y ⟨hyX, hyl⟩
    obtain ⟨⟨u, s⟩, hp⟩ := Φ.surjective ⟨y, hyX⟩
    rcases (hΦl (u, s)).1 (by rw [hp]; exact hyl) with h | h <;> dsimp only at h <;> subst h
    exacts [Or.inl ⟨u, congrArg Subtype.val hp⟩, Or.inr ⟨u, congrArg Subtype.val hp⟩]
  have hcd : ∀ y ∈ c false, y ∉ c true := by
    rintro y ⟨u, rfl⟩ ⟨u', hu'⟩
    exact zero_ne_one (congrArg Prod.snd (Φ.injective (Subtype.ext hu'))).symm
  have hc2 : ∀ {y b b'}, y ∈ c b → y ∈ c b' → b = b' := fun {y b b'} h h' => by
    cases b <;> cases b'
    exacts [rfl, (hcd y h h').elim, (hcd y h' h).elim, rfl]
  have hsel : ∀ b, ∃ b', frontier (L b) ⊆ c b' := fun b =>
    (isPreconnected_iff_subset_of_disjoint_closed.1 (hLpre b) _ _ (hc false) (hc true)
      ((hLfr b).1.trans hccov) (eq_empty_of_forall_notMem fun y hy => hcd y hy.2.1 hy.2.2)).elim
        (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  choose ρ hρ using hsel
  have hρs : ∀ b, ∃ b', ρ b' = b := fun b => by
    obtain ⟨y, hy⟩ : (c b).Nonempty := ⟨_, ⟨1, rfl⟩⟩
    obtain ⟨b', hb'⟩ := hends y (hcsub b hy)
    exact ⟨b', hc2 (hρ b' hb') hy⟩
  choose ρ' hρ' using hρs
  have hfr : ∀ b, frontier (L (ρ' b)) = c b := fun b => by
    refine subset_antisymm ((hρ _).trans_eq (by rw [hρ'])) fun y hy => ?_
    obtain ⟨b', hb'⟩ := hends y (hcsub b hy)
    by_cases h : b' = ρ' b
    · exact h ▸ hb'
    · have h1 : ρ b' ≠ b := fun hbb => h (((Finite.injective_iff_surjective).2
        fun b => ⟨ρ' b, hρ' b⟩) (hbb.trans (hρ' b).symm))
      exact absurd (hc2 (hρ b' hb') hy) h1
  -- the caps
  have hcap : ∀ b : Bool, ∃ g : planeDisc → Sphere2, IsEmbedding g ∧
      range g = closure (L (ρ' b)) ∧ (∀ u, g (inclusion sphere_subset_closedBall (circleRim u)) =
        (Φ (u, cond b 1 0) : Sphere2)) ∧ ∀ p, g p ∈ L (ρ' b) ↔ ‖p.1‖ < 1 := by
    intro b
    have hγ : IsEmbedding fun v => (Φ (circleRim.symm v, cond b 1 0) : Sphere2) :=
      IsEmbedding.subtypeVal.comp (Φ.isEmbedding.comp
        ((isEmbedding_prodMkLeft _).comp circleRim.symm.isEmbedding))
    obtain ⟨g, hg, hgr, hgγ, hgL⟩ := exists_disc_of_frontier (hL (ρ' b)).1.isOpen
      (by obtain ⟨x, -, hx⟩ := (hL (ρ' b)).1; exact hx ▸ isPreconnected_connectedComponentIn)
      (hL (ρ' b)).1.nonempty hγ ((hfr b).trans (circleRim.symm.surjective.range_comp
        (fun u => (Φ (u, cond b 1 0) : Sphere2))).symm)
    exact ⟨g, hg, hgr, fun u => (hgγ (circleRim u)).trans (by rw [circleRim.symm_apply_apply]), hgL⟩
  choose g hg hgr hgγ hgL using hcap
  let side : planeDisc → Circle := fun x =>
    if h : ‖x.1‖ = 1 then circleRim.symm ⟨x.1, mem_sphere_zero_iff_norm.2 h⟩ else 1
  have hside : ∀ u, side (inclusion sphere_subset_closedBall (circleRim u)) = u := fun u => by
    simp [side, mem_sphere_zero_iff_norm.1 (circleRim u).2]
  let θ : planeDisc × I → Sphere2 := fun z =>
    if z.2 = 0 then g false z.1 else if z.2 = 1 then g true z.1 else Φ (side z.1, z.2)
  have hθ0 : ∀ x, θ (x, 0) = g false x := fun x => if_pos rfl
  have hθ1 : ∀ x, θ (x, 1) = g true x := fun x => (if_neg one_ne_zero).trans (if_pos rfl)
  have hθs : ∀ u s, θ (inclusion sphere_subset_closedBall (circleRim u), s) =
      (Φ (u, s) : Sphere2) := fun u s => by
    by_cases h0 : s = 0
    · subst h0; rw [hθ0]; exact hgγ false u
    by_cases h1 : s = 1
    · subst h1; rw [hθ1]; exact hgγ true u
    exact ((if_neg h0).trans (if_neg h1)).trans (by rw [hside])
  have hrim : ∀ x : planeDisc, ‖x.1‖ = 1 →
      ∃ u, inclusion sphere_subset_closedBall (circleRim u) = x := fun x hx =>
    ⟨circleRim.symm ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, by rw [circleRim.apply_symm_apply]⟩
  have hrimn : ∀ u, ‖(inclusion sphere_subset_closedBall (circleRim u)).1‖ = 1 := fun u =>
    mem_sphere_zero_iff_norm.1 (circleRim u).2
  have hin : ∀ b p, ‖p.1‖ < 1 → g b p ∉ X := fun b p hp hX => by
    have hm := (hgL b p).2 hp
    rcases hX with h | h
    · exact (hL _).1.subset hm (Or.inl h)
    · obtain ⟨d, z, hz⟩ := mem_iUnion.1 h
      exact ((hL _).2 hm).2 (hz ▸ hdark d z)
  refine ⟨θ, ?_, ?_, ?_, ?_, fun v a => ?_, fun j a => ?_⟩
  · have hA : ∀ s : I, IsClosed {z : planeDisc × I | z.2 = s} :=
      fun s => isClosed_eq continuous_snd continuous_const
    have hS : IsClosed {z : planeDisc × I | ‖z.1.1‖ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h0 : ContinuousOn θ {z | z.2 = 0} :=
      ((hg false).continuous.comp continuous_fst).continuousOn.congr fun z hz => if_pos hz
    have h1 : ContinuousOn θ {z | z.2 = 1} :=
      ((hg true).continuous.comp continuous_fst).continuousOn.congr
        fun z (hz : z.2 = 1) => (if_neg (by rw [hz]; exact one_ne_zero)).trans (if_pos hz)
    have h2 : ContinuousOn θ {z | ‖z.1.1‖ = 1} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : {z : planeDisc × I | ‖z.1.1‖ = 1}.domRestrict θ = fun z =>
          (Φ (circleRim.symm ⟨z.1.1.1, mem_sphere_zero_iff_norm.2 z.2⟩, z.1.2) : Sphere2) := by
        funext ⟨⟨x, s⟩, hz⟩
        obtain ⟨u, rfl⟩ := hrim x hz
        refine (hθs u s).trans ?_
        show _ = (Φ (circleRim.symm (circleRim u), s) : Sphere2)
        rw [circleRim.symm_apply_apply]
      rw [this]
      fun_prop
    exact (h2.union_of_isClosed (h0.union_of_isClosed h1 (hA 0) (hA 1)) hS
      ((hA 0).union (hA 1))).mono fun z hz => hz
  · have hclass : ∀ z ∈ cylinderFrontier, (∃ u, z.1 = inclusion sphere_subset_closedBall
        (circleRim u)) ∨ (‖z.1.1‖ < 1 ∧ ∃ b : Bool, z.2 = cond b 1 0) := fun z hz => by
      rcases (mem_closedBall_zero_iff.1 z.1.2).lt_or_eq with h | h
      · refine Or.inr ⟨h, ?_⟩
        rcases hz.resolve_left h.ne with h' | h'
        exacts [⟨false, h'⟩, ⟨true, h'⟩]
      · exact Or.inl ((hrim z.1 h).imp fun u hu => hu.symm)
    have hgb : ∀ x (b : Bool), θ (x, cond b 1 0) = g b x := fun x b => by
      cases b
      exacts [hθ0 x, hθ1 x]
    rintro ⟨x, s⟩ hp ⟨x', s'⟩ hq h
    rcases hclass _ hp with ⟨u, hu : x = _⟩ | ⟨hn, b, hs : s = _⟩ <;>
      rcases hclass _ hq with ⟨u', hu' : x' = _⟩ | ⟨hn', b', hs' : s' = _⟩
    · subst hu hu'
      rw [hθs, hθs] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Φ.injective (Subtype.ext h))
      rfl
    · subst hu hs'
      rw [hθs, hgb] at h
      exact absurd (h ▸ (Φ (u, s)).2) (hin b' x' hn')
    · subst hs hu'
      rw [hgb, hθs] at h
      exact absurd (h.symm ▸ (Φ (u', s')).2) (hin b x hn)
    · subst hs hs'
      rw [hgb, hgb] at h
      obtain rfl : b = b' := by
        have hb : ρ' b = ρ' b' := by
          have h1 := (hgL b x).2 hn
          have h2 := (hgL b' x').2 hn'
          rw [h] at h1
          have he := (hL _).1.eq_of_mem (hL _).1 h1 h2
          cases e : ρ' b <;> cases e' : ρ' b' <;> rw [e, e'] at he <;>
            first | rfl | exact absurd he hLne | exact absurd he.symm hLne
        rw [← hρ' b, hb, hρ']
      exact Prod.ext ((hg b).injective h) rfl
  · refine eq_univ_of_forall fun y => ?_
    by_cases hyX : y ∈ X
    · obtain ⟨⟨u, s⟩, hp⟩ := Φ.surjective ⟨y, hyX⟩
      exact ⟨(_, s), Or.inl (hrimn u), (hθs u s).trans (congrArg Subtype.val hp)⟩
    · have hyl : y ∈ P.light := by
        rcases P.cover y with (hd | hl) | ⟨v, hv⟩
        · obtain ⟨d, z, hz⟩ := hqc y hd fun v hv => hyX (Or.inl (mem_iUnion.2 ⟨v, hv⟩))
          exact absurd (show y ∈ X from Or.inr (mem_iUnion.2 ⟨d, z, hz⟩)) hyX
        · exact hl
        · exact absurd (show y ∈ X from Or.inl (mem_iUnion.2 ⟨v, hv⟩)) hyX
      obtain ⟨b, hb⟩ := hLcov y hyl
      obtain ⟨b', hb'⟩ : ∃ b', ρ' b' = b := Finite.injective_iff_surjective.1
        (LeftInverse.injective (g := ρ) hρ') b
      obtain ⟨x, hx⟩ := (hgr b').ge (hb'.symm ▸ hb)
      cases b'
      · exact ⟨(x, 0), Or.inr (Or.inl rfl), (hθ0 x).trans hx⟩
      · exact ⟨(x, 1), Or.inr (Or.inr rfl), (hθ1 x).trans hx⟩
  · rintro ⟨x, s⟩ hz
    have hlc : ∀ b x, g b x ∈ P.light := fun b x => closure_minimal
      (fun w hw => ((hL _).2 hw).1) P.isClosed_light ((hgr b).le (mem_range_self x))
    rcases hz with h | h | h
    · obtain ⟨u, rfl⟩ := hrim x h
      rw [hθs]
      exact hΦl _
    · obtain rfl : s = 0 := h
      exact iff_of_true ((hθ0 x).symm ▸ hlc false x) (Or.inl rfl)
    · obtain rfl : s = 1 := h
      exact iff_of_true ((hθ1 x).symm ▸ hlc true x) (Or.inr rfl)
  · obtain ⟨u, d, hd⟩ := hΦ (Sum.inl v) a
    exact ⟨_, d, hrimn u, fun s => (congrArg Subtype.val (hd s)).trans (hθs u _).symm⟩
  · obtain ⟨u, d, hd⟩ := hΦ (Sum.inr j) a
    exact ⟨_, d, hrimn u, fun s => (congrArg Subtype.val (hd s)).trans (hθs u _).symm⟩

end Canon.Sphere2.Painting
