import Canon.Lemmas.FactorizationHomology.FramedOperad
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.OverSliceClasses
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Published3.FactorizationHomology.LittleDiscsOver
import Canon.Published3.InfinityCat.ActivePart.Sanity

/-!
# Tests for the discs over a framed manifold

* `discsToFramed_vertex`, `discsToFramed_edge`: the discs as framed manifolds, on objects and
  morphisms.
* `exists_vertex_iff`: the unions of discs over `M` are those with a framed embedding in `M`.
* `existsUnique_vertex`, `exists_edge_iff_joined`: the objects over `M` are the framed embeddings of
  discs in `M`, and the morphisms are the rectilinear embeddings of discs with a path of framed
  embeddings in `M`.
* `isRightFibration_forget`: framed embeddings in `M` are restricted along embeddings of discs.
-/

namespace Published3.LittleDiscsOverSanity

open CategoryTheory Simplicial Limits Opposite FactorizationHomology _root_.InfinityCat SSet

variable {n : ℕ}

/-- The union of `k` discs goes to the framed manifold of `k` discs. -/
theorem discsToFramed_vertex (X : LittleDiscs n) :
    (discsToFramed n).app _ (OperadicNerve.vertex X) = FrOp.vertex (discFamily n X.1) :=
  CoherentNerve.vertex_ext rfl

/-- A rectilinear embedding of discs goes to itself, as a framed embedding. -/
theorem discsToFramed_edge {X Y : LittleDiscs n} (f : X ⟶ Y) :
    (discsToFramed n).app _ (OperadicNerve.edge f) =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ ((rectilinearToFramed n).map f)) := by
  refine (CoherentNerve.nerveEdge_map (discsFunctor n) f).trans ?_
  exact congrArg (fun g => (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    (underlying_discsFunctor_map f)

/-- A morphism of families of framed manifolds is active if it sends no member to the base point. -/
theorem edge_mem_activePart_iff {X Y : FrFam.{1} n} (f : X ⟶ Y) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈ (activePart (FrOp.proj.{1} n)).obj _ ↔
      ∀ i, FrFam.Hom.index f i ≠ none :=
  ActivePartSanity.mem_activePart_iff (FrOp.proj_app_edge f)

theorem vertex_mem_activePart (X : LittleDiscs n) :
    OperadicNerve.vertex X ∈ (activePart (littleDiscsProj n)).obj _ := by
  intro i j h a
  obtain rfl := Subsingleton.elim (α := Fin 1) i j
  have := congrFun (((littleDiscsProj n).app _ (OperadicNerve.vertex X)).map_id i) a
  exact fun e => Option.some_ne_none a (this.symm.trans e)

theorem littleDiscs_edge_mem_iff {X Y : LittleDiscs n} (g : X ⟶ Y) :
    OperadicNerve.edge g ∈ (activePart (littleDiscsProj n)).obj _ ↔
      ∀ i, OperadicNerve.Fam.Hom.index g i ≠ none :=
  ActivePartSanity.mem_activePart_iff (OperadicNerve.proj_app_edge g)

/-- A triangle of framed embeddings of discs is active if its edges are. -/
theorem mem_activePart_of_faces {t : (FrOp.{1} n) _⦋2⦌}
    (h : ∀ i, (FrOp.{1} n).δ i t ∈ (activePart (FrOp.proj.{1} n)).obj _) :
    t ∈ (activePart (FrOp.proj.{1} n)).obj (op ⦋2⦌) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij'
  · have := ((FrOp.proj.{1} n).app _ t).map_id i
    exact fun a e => Option.some_ne_none a ((congrFun this a).symm.trans e)
  · obtain ⟨k, rfl, rfl⟩ := (by decide : ∀ i j : Fin 3, i < j →
      ∃ k : Fin 3, k.succAbove (0 : Fin 2) = i ∧ k.succAbove (1 : Fin 2) = j) i j hij'
    have key := h k
    change ∀ (i j : Fin 2) (h : i ≤ j) (a),
      ((FrOp.proj.{1} n).app _ ((FrOp.{1} n).map _ t)).map (homOfLE h) a ≠ none at key
    rw [NatTrans.naturality_apply (FrOp.proj.{1} n) _ t] at key
    exact key 0 1 zero_le_one

theorem quasicategory_activePart : Quasicategory (activePart (FrOp.proj.{1} n) : SSet.{1}) := by
  have (a b : FrFam.{1} n) : KanComplex (SimplicialCategory.sHom a b) :=
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : Quasicategory (FrOp.{1} n) :=
    inferInstanceAs (Quasicategory (SimplicialNerve (FrFam.{1} n)))
  have h : edgeSubcomplex (FrOp.{1} n) ((activePart (FrOp.proj.{1} n)).obj (op ⦋1⦌)) =
      activePart (FrOp.proj.{1} n) := by
    ext d σ
    exact (ActivePartSanity.mem_activePart_iff_edges (d := d.unop.len)).symm
  rw [← h]
  refine quasicategory_edgeSubcomplex _ fun t h₂ h₀ => ?_
  obtain ⟨X₀, X₁, X₂, α, β, ht⟩ := ComposableArrows.mk₂_surjective
    (show ComposableArrows FinPtd.{1} 2 from (FrOp.proj n).app _ t)
  have hd (i : Fin 3) : (FrOp.proj n).app _ ((FrOp.{1} n).δ i t) = (nerve FinPtd.{1}).δ i
      (ComposableArrows.mk₂ α β) :=
    (SSet.δ_naturality_apply (FrOp.proj n) i t).trans (congrArg ((nerve FinPtd.{1}).δ i) ht)
  have h₂' := (ActivePartSanity.mem_activePart_iff (m := X₀.card) (n := X₁.card)
    ((hd 2).trans (nerve.δ₂_mk₂_eq α β))).1 h₂
  have h₀' := (ActivePartSanity.mem_activePart_iff (m := X₁.card) (n := X₂.card)
    ((hd 0).trans (nerve.δ₀_mk₂_eq α β))).1 h₀
  refine (ActivePartSanity.mem_activePart_iff (m := X₀.card) (n := X₂.card)
    ((hd 1).trans (nerve.δ₁_mk₂_eq α β))).2 fun a ha => ?_
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (h₂' a)
  exact h₀' b ((congrArg (Option.bind · β) hb).symm.trans ha)

/-- The framed embedding in `M` that an object over `M` is, as a morphism of framed manifolds. -/
noncomputable def embedding {M : FramedManifold n} (v : (littleDiscsOver M) _⦋0⦌) :
    (activePart (FrOp.proj.{1} n) : SSet.{1}) _⦋1⦌ :=
  (altSliceOver.structureEdge (manifoldVertex M)
    ((pullback.snd (activeDiscsToFramed n) (altSliceOver.forget _)).app _ v)).edge

theorem snd_eq_coneVertex {M : FramedManifold n} (v : (littleDiscsOver M) _⦋0⦌)
    {e : (activePart (FrOp.proj.{1} n) : SSet.{1}) _⦋1⦌} (h : (embedding v).1 = e.1)
    (he : (activePart (FrOp.proj n) : SSet.{1}).δ 0 e = manifoldVertex M) :
    (pullback.snd (activeDiscsToFramed n) (altSliceOver.forget _)).app _ v =
      altSliceOver.coneVertex (manifoldVertex M) e he := by
  obtain ⟨_, hs⟩ := altSliceOver.exists_eq_coneVertex (manifoldVertex M)
    ((pullback.snd (activeDiscsToFramed n) (altSliceOver.forget _)).app _ v)
  exact hs.trans (altSliceOver.coneVertex_congr (Subtype.ext h) _ _)

/-- The objects over `M` with the underlying union of discs `X` are the framed embeddings of `X` in
`M`. -/
theorem existsUnique_vertex (M : FramedManifold n) (X : LittleDiscs n)
    (f : FramedEmbeddings (discFamily.{1} n X.1) (FrFam.single (Sum.inr M))) :
    ∃! v : (littleDiscsOver M) _⦋0⦌,
      ((littleDiscsOver.forget M).app _ v).1 = OperadicNerve.vertex X ∧
        (embedding v).1 = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) := by
  let e : (activePart (FrOp.proj n) : SSet.{1}) _⦋1⦌ :=
    ⟨_, (edge_mem_activePart_iff f.1).2 f.2⟩
  have he : (activePart (FrOp.proj n) : SSet.{1}).δ 0 e = manifoldVertex M :=
    Subtype.ext (FrOp.δ_zero_ofNerve_app_mk₁ f.1)
  obtain ⟨v, hv, hv'⟩ := exists_pullback_app (r₁ := activeDiscsToFramed n)
    (⟨_, vertex_mem_activePart X⟩ : (activePart (littleDiscsProj n) : SSet.{1}) _⦋0⦌)
    (altSliceOver.coneVertex (manifoldVertex M) e he)
    (Subtype.ext ((discsToFramed_vertex X).trans ((FrOp.δ_one_ofNerve_app_mk₁ f.1).symm.trans
      (congrArg Subtype.val (altSliceOver.forget_app_coneVertex _ e he).symm))))
  have hE : embedding v = e :=
    (congrArg (fun s => (altSliceOver.structureEdge (manifoldVertex M) s).edge) hv').trans
      (altSliceOver.structureEdge_coneVertex _ e he)
  refine ⟨v, ⟨congrArg Subtype.val hv, congrArg Subtype.val hE⟩, fun w hw => ?_⟩
  exact pullback_app_ext ((Subtype.ext hw.1).trans hv.symm)
    ((snd_eq_coneVertex w hw.2 he).trans hv'.symm)

/-- The objects over `M` are the unions of discs that have a framed embedding in `M`. -/
theorem exists_vertex_iff (M : FramedManifold n) (X : LittleDiscs n) :
    (∃ v : (littleDiscsOver M) _⦋0⦌,
      ((littleDiscsOver.forget M).app _ v).1 = OperadicNerve.vertex X) ↔
        Nonempty (FramedEmbeddings (discFamily.{1} n X.1) (FrFam.single (Sum.inr M))) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨e, h₁, h₀⟩ := altSliceOver.exists_edge_of_vertex (manifoldVertex M)
      ((pullback.snd (activeDiscsToFramed n) (altSliceOver.forget _)).app _ v)
    have h₁' : (FrOp.{1} n).δ 1 e.1 = FrOp.vertex (discFamily n X.1) :=
      (congrArg Subtype.val (h₁.trans (snd_app_pullback v))).trans
        ((congrArg ((discsToFramed n).app _) hv).trans (discsToFramed_vertex X))
    obtain ⟨f, hf⟩ := FrOp.exists_eq_ofNerve_app_mk₁_of_δ e.1 h₁' (congrArg Subtype.val h₀)
    exact ⟨⟨f, (edge_mem_activePart_iff f).1 (hf ▸ e.2)⟩⟩
  · rintro ⟨f⟩
    obtain ⟨v, hv, -⟩ := existsUnique_vertex M X f
    exact ⟨v, hv.1⟩

/-- The centre of the disc. -/
def centre (n : ℕ) : (openDisc n).support :=
  ⟨0, (FramedManifold.mem_support_restrict_iff _ _ _).2 ⟨FrGraph.mem_support_lin_iff.2 rfl, by
    change ‖WithLp.toLp 2 (0 : Fin n → ℝ)‖ < 1
    rw [WithLp.toLp_zero, norm_zero]
    exact one_pos⟩⟩

/-- Over the empty manifold there is only the empty union of discs. -/
theorem exists_vertex_empty_iff (X : LittleDiscs n) :
    (∃ v : (littleDiscsOver (FramedManifold.empty n)) _⦋0⦌,
      ((littleDiscsOver.forget _).app _ v).1 = OperadicNerve.vertex X) ↔ X.1 = 0 := by
  rw [exists_vertex_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine Nat.eq_zero_of_not_pos fun hX => ?_
    rcases hi : f.1 ⟨0, hX⟩ with c | ⟨j, e⟩
    · exact hf ⟨0, hX⟩ (congrArg FrFam.Slot.index hi)
    · exact FramedManifold.isEmpty_support_empty _ (e.map (centre n)).2
  · intro hX
    have : IsEmpty (Fin X.1) := by rw [hX]; infer_instance
    exact ⟨⟨fun i => isEmptyElim (α := Fin X.1) i, fun i => isEmptyElim (α := Fin X.1) i⟩,
      fun i => isEmptyElim (α := Fin X.1) i⟩

/-- A disc is an object over itself. -/
theorem exists_vertex_openDisc (X : LittleDiscs n) (hX : X.1 = 1) :
    ∃ v : (littleDiscsOver (openDisc n)) _⦋0⦌,
      ((littleDiscsOver.forget _).app _ v).1 = OperadicNerve.vertex X := by
  rw [exists_vertex_iff, hX]
  exact ⟨⟨𝟙 (discFamily.{1} n 1), fun i => Option.some_ne_none i⟩⟩

/-- The edges of a space of morphisms are the paths. -/
theorem exists_edge_sHom_iff {X Y : FrFam.{1} n} {f g : X ⟶ Y} :
    (∃ e : (SimplicialCategory.sHom X Y) _⦋1⦌,
      (SimplicialCategory.sHom X Y).δ 1 e = SimplicialCategory.homEquiv' X Y f ∧
        (SimplicialCategory.sHom X Y).δ 0 e = SimplicialCategory.homEquiv' X Y g) ↔
      Joined f g := by
  rw [FrFam.homEquiv'_eq, FrFam.homEquiv'_eq]
  constructor
  · rintro ⟨e, h₁, h₀⟩
    exact ⟨TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv (SSet.Edge.mk e h₁ h₀))⟩
  · rintro ⟨γ⟩
    let e := (TopCat.toSSetObjEdgeEquiv (X := TopCat.of (X ⟶ Y))).symm (TopCat.pathEquiv.symm γ)
    exact ⟨e.edge, e.src_eq, e.tgt_eq⟩

/-- The morphisms over `M` from an embedding `f` of `X` to an embedding `f'` of `Y` are given by a
rectilinear embedding `g` of `X` in `Y` and a path from `f` to the restriction of `f'` along `g`. -/
theorem exists_edge_iff_joined {M : FramedManifold n} {X Y : LittleDiscs n} (g : X ⟶ Y)
    {f : discFamily.{1} n X.1 ⟶ FrFam.single (Sum.inr M)}
    {f' : discFamily.{1} n Y.1 ⟶ FrFam.single (Sum.inr M)} {v v' : (littleDiscsOver M) _⦋0⦌}
    (hv : ((littleDiscsOver.forget M).app _ v).1 = OperadicNerve.vertex X)
    (hv' : ((littleDiscsOver.forget M).app _ v').1 = OperadicNerve.vertex Y)
    (hf : (embedding v).1 = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (hf' : (embedding v').1 = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f')) :
    (∃ E : SSet.Edge v v', ((littleDiscsOver.forget M).app _ E.edge).1 = OperadicNerve.edge g) ↔
      (∀ i, OperadicNerve.Fam.Hom.index g i ≠ none) ∧
        Joined f ((rectilinearToFramed n).map g ≫ f') := by
  have := quasicategory_activePart (n := n)
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨(littleDiscs_edge_mem_iff g).1 (hE ▸ ((littleDiscsOver.forget M).app _ E.edge).2), ?_⟩
    obtain ⟨θ⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2
      (altSliceOver.map_comp_structureHom (manifoldVertex M)
        (E.map (pullback.snd (activeDiscsToFramed n) (altSliceOver.forget _))))
    have hg : ((altSliceOver.forget _).app _ ((pullback.snd (activeDiscsToFramed n)
        (altSliceOver.forget (SSet.yonedaEquiv.symm (manifoldVertex M)))).app _ E.edge)).1 =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ ((rectilinearToFramed n).map g)) :=
      (congrArg Subtype.val (congrArg (fun φ : littleDiscsOver M ⟶ _ => φ.app _ E.edge)
        pullback.condition).symm).trans ((congrArg ((discsToFramed n).app _) hE).trans
          (discsToFramed_edge g))
    obtain ⟨e, he, he', -⟩ := CoherentNerve.exists_triangle_of_faces θ.simplex.1
      ((rectilinearToFramed n).map g) f' f ((congrArg Subtype.val θ.d₂).trans hg)
      ((congrArg Subtype.val θ.d₀).trans hf') ((congrArg Subtype.val θ.d₁).trans hf)
    exact exists_edge_sHom_iff.1 ⟨e, he', he⟩
  · rintro ⟨hg, hj⟩
    obtain ⟨e, he', he⟩ := exists_edge_sHom_iff.2 hj
    let t : (FrOp.{1} n) _⦋2⦌ := CoherentNerve.triangle ((rectilinearToFramed n).map g) f' e he
    have t₂ : (FrOp.{1} n).δ 2 t = _ := CoherentNerve.δ_two_triangle _ _ e he
    have t₀ : (FrOp.{1} n).δ 0 t = _ := CoherentNerve.δ_zero_triangle _ _ e he
    have t₁ : (FrOp.{1} n).δ 1 t = _ := CoherentNerve.δ_one_triangle _ _ e he
    rw [he', Equiv.symm_apply_apply] at t₁
    let θ : (activePart (FrOp.proj.{1} n) : SSet.{1}) _⦋2⦌ :=
      ⟨t, mem_activePart_of_faces fun i => by
        match i with
        | 0 => exact (t₀.trans hf'.symm) ▸ (embedding v').2
        | 1 => exact (t₁.trans hf.symm) ▸ (embedding v).2
        | 2 => exact t₂ ▸ (edge_mem_activePart_iff _).2 (index_rectilinearToFramed g ▸ hg)⟩
    have h₀ : (activePart (FrOp.proj.{1} n) : SSet.{1}).δ 0
        ((activePart (FrOp.proj.{1} n) : SSet.{1}).δ 0 θ) = manifoldVertex M :=
      Subtype.ext ((congrArg ((FrOp.{1} n).δ 0) t₀).trans (FrOp.δ_zero_ofNerve_app_mk₁ f'))
    have h₁ : (activePart (FrOp.proj.{1} n) : SSet.{1}).δ 0
        ((activePart (FrOp.proj.{1} n) : SSet.{1}).δ 1 θ) = manifoldVertex M :=
      Subtype.ext ((congrArg ((FrOp.{1} n).δ 0) t₁).trans (FrOp.δ_zero_ofNerve_app_mk₁ f))
    obtain ⟨E, hE, hE'⟩ := exists_pullback_app (r₁ := activeDiscsToFramed n)
      (⟨_, (littleDiscs_edge_mem_iff g).2 hg⟩ : (activePart (littleDiscsProj n) : SSet.{1}) _⦋1⦌)
      (altSliceOver.coneEdge (manifoldVertex M) θ h₀)
      (Subtype.ext ((discsToFramed_edge g).trans (t₂.symm.trans
        (congrArg Subtype.val (altSliceOver.forget_app_coneEdge _ θ h₀).symm))))
    have d₁ (i : Fin 2) := (SSet.δ_naturality_apply (pullback.fst (activeDiscsToFramed n)
      (altSliceOver.forget _)) i E).trans
        (congrArg ((activePart (littleDiscsProj n) : SSet.{1}).δ i) hE)
    have d₂ (i : Fin 2) := (SSet.δ_naturality_apply (pullback.snd (activeDiscsToFramed n)
      (altSliceOver.forget _)) i E).trans
        (congrArg ((altSliceOver (SSet.yonedaEquiv.symm (manifoldVertex M))).δ i) hE')
    exact ⟨SSet.Edge.mk E
      (pullback_app_ext ((d₁ 1).trans (Subtype.ext ((OperadicNerve.δ_one_edge g).trans hv.symm)))
        ((d₂ 1).trans ((altSliceOver.δ_one_coneEdge _ θ h₀ h₁).trans
          (snd_eq_coneVertex v (e := (activePart (FrOp.proj n) : SSet.{1}).δ 1 θ)
            (hf.trans t₁.symm) h₁).symm)))
      (pullback_app_ext ((d₁ 0).trans (Subtype.ext ((OperadicNerve.δ_zero_edge g).trans hv'.symm)))
        ((d₂ 0).trans ((altSliceOver.δ_zero_coneEdge _ θ h₀).trans
          (snd_eq_coneVertex v' (e := (activePart (FrOp.proj n) : SSet.{1}).δ 0 θ)
            (hf'.trans t₀.symm) h₀).symm))), congrArg Subtype.val hE⟩

/-- The functor to the discs is a right fibration: a framed embedding of discs in `M` is restricted
along the embeddings of discs in these discs. -/
theorem isRightFibration_forget (M : FramedManifold n) :
    _root_.InfinityCat.IsRightFibration (littleDiscsOver.forget M) := by
  have := quasicategory_activePart (n := n)
  exact (LiftsHomotopiesFromOne.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (.altSliceOver_forget (manifoldVertex M))).isRightFibration

end Published3.LittleDiscsOverSanity
