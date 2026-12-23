import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FullyDualizable
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Transport
import Canon.CobordismLurie.DualizablePart.Proofs.Generators.Part

/-!
# Full dualizability from cells with adjoints among them, in any universe

For small targets an object is fully dualizable when it lies in a family of morphisms of all
dimensions each of which is a left and a right adjoint with partner, unit and counit again in the
family.  In a target of any universe such a family has a countable part that contains the object,
and that part lies in a small piece of the target.  There the small theorem applies.

## Main definitions

* `StandardForms.AnySize.HasAdjointsAmong G`: the condition on the family `G`.

## Main results

* `StandardForms.AnySize.HasAdjointsAmong.exists_small`: the countable part in small pieces.
* `StandardForms.AnySize.isFullyDualizable_of_adjointsAmong`: the theorem.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLurie.AnyUniverse
open CobordismLurie.DualizablePart (sectR_one_eq_sectL_succ)

noncomputable section

namespace StandardForms.AnySize

section Definitions

variable {N k : ℕ} {Z Z' : NUpleSimplicialSpace.{w} N}

/-- An arrow between `k`-morphisms as a `(k + 1)`-morphism, in any universe. -/
def raise (c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋1⦌)) : SSet.π₀ (((Z.cells (k + 1)) _⦋1⦌) _⦋0⦌) :=
  SSet.mapπ₀ (Z.map (eqToHom (Functor.congr_obj (sectR_one_eq_sectL_succ k N) ⦋1⦌).symm).op) c

/-- The class `c` of `k`-morphisms is the edge `pq` of an adjunction whose edge `p'q'`, unit and
counit are among the given morphisms. -/
def IsAdjointIn (G : ∀ k, Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌))) (p q p' q' : Fin 5)
    (c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)) : Prop :=
  ∃ (ω : levelPoint (Z.cells k) 4) (η ε : HoArrow ((Z.cells k) _⦋1⦌)),
    UnitCounitCellOf (Z.cells k) ω η ε ∧ SSet.π₀.mk (edgeOf (Z.cells k) ω p q) = c ∧
    SSet.π₀.mk (edgeOf (Z.cells k) ω p' q') ∈ G k ∧
    raise η.edgeClass ∈ G (k + 1) ∧ raise ε.edgeClass ∈ G (k + 1)

/-- Every given morphism is a left and a right adjoint, with the partner, the unit and the counit
again among the given ones. -/
def HasAdjointsAmong (G : ∀ k, Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌))) : Prop :=
  ∀ k, 0 < k → k < N → ∀ c ∈ G k, IsAdjointIn G 1 2 2 3 c ∧ IsAdjointIn G 2 3 1 2 c

/-- For small spaces this is the condition of the small theorem. -/
theorem hasAdjointsAmong_iff {Z : NUpleSimplicialSpace.{0} N}
    {G : ∀ k, Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌))} :
    HasAdjointsAmong G ↔ CobordismLurie.DualizablePart.HasAdjointsAmong G := Iff.rfl

/-- The map on components of `k`-morphisms given by a map of spaces. -/
abbrev mapCells (f : Z ⟶ Z') (k : ℕ) (c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)) :
    SSet.π₀ (((Z'.cells k) _⦋1⦌) _⦋0⦌) :=
  SSet.mapπ₀ (((cellsMap k f).app (op ⦋1⦌)).app (op ⦋0⦌)) c

/-- Raising arrows is natural. -/
theorem raise_map (f : Z ⟶ Z') (u : HoArrow ((Z.cells k) _⦋1⦌)) :
    raise (u.map ((cellsMap k f).app (op ⦋1⦌))).edgeClass =
      mapCells f (k + 1) (raise u.edgeClass) := by
  rw [FusionFieldTheory.edgeClass_map]
  exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans
    ((congrArg (SSet.mapπ₀ · u.edgeClass) (f.naturality _).symm).trans
      (SSet.mapπ₀_comp_apply _ _ _))

end Definitions

section Supported

variable {D : Type} [SmallCategory D]

/-- The components of a construction of spaces with countable support have countable support. -/
theorem isCountablySupported_π₀ {F : (D ⥤ SSet.{w}) ⥤ SSet.{w}}
    (hF : IsCountablySupportedSpace F) : IsCountablySupported (F ⋙ SSet.π₀Functor) := by
  refine .of_surjective (hF (op ⦋0⦌)) (Functor.whiskerLeft F SSet.toπ₀NatTrans)
    (fun _ => SSet.π₀.mk_surjective)
    (fun X a b => ∃ e : (F.obj X) _⦋1⦌, (F.obj X).δ 1 e = a ∧ (F.obj X).δ 0 e = b)
    (.exists_ (hF (op ⦋1⦌)) _ (.and (.eq (hF (op ⦋0⦌)) _ _ ?_ ?_) (.eq (hF (op ⦋0⦌)) _ _ ?_ ?_)))
    (fun _ _ _ ⟨e, h₁, h₀⟩ => SSet.π₀.sound (SSet.Edge.mk e h₁ h₀))
    fun _ _ _ h => ((SSet.π₀.mk_eq_mk_iff _ _).1 h).mono fun _ _ ⟨e⟩ => ⟨e.edge, e.src_eq, e.tgt_eq⟩
  · exact fun f p => (NatTrans.naturality_apply (F.map f) _ _).symm
  · exact fun f p => rfl
  · exact fun f p => (NatTrans.naturality_apply (F.map f) _ _).symm
  · exact fun f p => rfl

/-- Components over a retracting subdiagram are told apart in the whole diagram. -/
theorem mapπ₀_incl_injective {F : (D ⥤ SSet.{w}) ⥤ SSet.{w}} (hF : IsCountablySupportedSpace F)
    {X : D ⥤ SSet.{w}} {Y : SubDiagram X} (hY : RetractsCountable Y) :
    Function.Injective (SSet.mapπ₀ (F.map Y.incl)) := fun a b h =>
  have hG := isCountablySupported_π₀ hF
  (IsSupportedPred.eq (F := FunctorToTypes.prod _ _) hG (fun _ p => p.1) (fun _ p => p.2)
    (fun _ _ => rfl) fun _ _ => rfl).of_incl (hG.prod hG) hY (a, b) h

variable {N j : ℕ} {Φ : (D ⥤ SSet.{w}) ⥤ NUpleSimplicialSpace.{w} N}

/-- Presenting an adjunction with given unit and counit is supported. -/
theorem isSupportedPred_unitCounitCellOf (hΦ : HasSupportedLevels Φ) :
    IsSupportedPred (F := FunctorToTypes.prod (cellsPoints Φ j 4)
        (FunctorToTypes.prod (hoArrows (cellsRow Φ j 1)) (hoArrows (cellsRow Φ j 1))))
      fun X p => UnitCounitCellOf ((cellsFunctor.{w} j).obj (Φ.obj X)) p.1 p.2.1 p.2.2 := by
  refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 2) _ (.exists_
    (isCountablySupported_hoArrows_cellsRow hΦ j 2) _ ?_)
  iterate 6 refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 1) _ ?_
  repeat' apply IsSupportedPred.and
  all_goals first
    | refine isSupportedPred_eq_points hΦ _ _ ?_ ?_
    | refine isSupportedPred_isComposite_cells hΦ _ _ _ ?_ ?_ ?_
    | refine isSupportedPred_isHorizontalComposite hΦ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    | refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 1) _ (.and
        (isSupportedPred_isComposite_cells hΦ _ _ _ ?_ ?_ ?_)
        (isSupportedPred_isComposite_cells hΦ _ _ _ ?_ ?_ ?_))
  all_goals repeat' first
    | with_reducible refine isNaturalFamily_id ?_
    | with_reducible refine isNaturalFamily_δ _ ?_
    | with_reducible refine isNaturalFamily_src ?_
    | with_reducible refine isNaturalFamily_tgt ?_
    | with_reducible refine isNaturalFamily_edgeOf ?_ _ _
    | with_reducible refine isNaturalFamily_triangleOf ?_ _ _ _
    | exact fun _ _ _ _ => rfl
  · exact isNaturalFamily_map _ (isNaturalFamily_map _ (isNaturalFamily_map _ fun _ _ _ _ => rfl))

variable {X : D ⥤ SSet.{w}}

/-- An adjunction of cells lies in every subdiagram above some small one. -/
theorem exists_small_unitCounitCellOf (hΦ : HasSupportedLevels Φ)
    {ω : levelPoint ((Φ.obj X).cells j) 4} {η ε : HoArrow (((Φ.obj X).cells j) _⦋1⦌)}
    (h : UnitCounitCellOf ((Φ.obj X).cells j) ω η ε) :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y, T ≤ Y →
      ∃ (ω' : levelPoint ((Φ.obj Y.diagram).cells j) 4)
        (η' ε' : HoArrow (((Φ.obj Y.diagram).cells j) _⦋1⦌)),
        UnitCounitCellOf ((Φ.obj Y.diagram).cells j) ω' η' ε' ∧
        mapPoint (cellsMap j (Φ.map Y.incl)) ω' = ω ∧
        η'.map ((cellsMap j (Φ.map Y.incl)).app (op ⦋1⦌)) = η ∧
        ε'.map ((cellsMap j (Φ.map Y.incl)).app (op ⦋1⦌)) = ε := by
  let F := FunctorToTypes.prod (cellsPoints Φ j 4)
    (FunctorToTypes.prod (hoArrows (cellsRow Φ j 1)) (hoArrows (cellsRow Φ j 1)))
  have hA := isCountablySupported_hoArrows_cellsRow hΦ j 1
  have hF : IsCountablySupported F := (isCountablySupported_cellsPoints hΦ j 4).prod (hA.prod hA)
  obtain ⟨W₀, f₀, b, hW₀, hb⟩ := hF.exists_preimage X (ω, η, ε)
  obtain ⟨W, g, f, hW, hg, hp⟩ := (isSupportedPred_unitCounitCellOf hΦ).exists_stage f₀ hW₀ b
    (by rw [hb]; exact h)
  refine ⟨SubDiagram.range f, isSmall_range f fun K m => have := hW K m; inferInstance,
    fun Y hTY => ?_⟩
  obtain ⟨v, hv⟩ := Y.exists_lift f fun K m x => hTY (K, m) ⟨x, rfl⟩
  have e : F.map Y.incl (F.map v (F.map g b)) = (ω, η, ε) := by
    rw [← Functor.map_comp_apply, hv, ← Functor.map_comp_apply, hg]
    exact hb
  exact ⟨_, _, _, (isSupportedPred_unitCounitCellOf hΦ).map v hp, congrArg Prod.fst e,
    congrArg (fun p => p.2.1) e, congrArg (fun p => p.2.2) e⟩

/-- An adjunction with partner, unit and counit among given morphisms is one over every retracting
subdiagram above some small one, with finitely many of the given morphisms. -/
theorem IsAdjointIn.exists_small (hΦ : HasSupportedLevels Φ)
    {G : ∀ k, Set (SSet.π₀ ((((Φ.obj X).cells k) _⦋1⦌) _⦋0⦌))} {p q p' q' : Fin 5}
    {c : SSet.π₀ ((((Φ.obj X).cells j) _⦋1⦌) _⦋0⦌)} (h : IsAdjointIn G p q p' q' c) :
    ∃ (T : SubDiagram X), T.IsSmall ∧ ∃ d ∈ G j, ∃ e ∈ G (j + 1), ∃ f ∈ G (j + 1),
      ∀ Y, T ≤ Y → RetractsCountable Y →
        ∀ H : ∀ k, Set (SSet.π₀ ((((Φ.obj X).cells k) _⦋1⦌) _⦋0⦌)),
          d ∈ H j → e ∈ H (j + 1) → f ∈ H (j + 1) → ∀ c', mapCells (Φ.map Y.incl) j c' = c →
            IsAdjointIn (fun k => mapCells (Φ.map Y.incl) k ⁻¹' H k) p q p' q' c' := by
  obtain ⟨ω, η, ε, hω, rfl, hd, he, hf⟩ := h
  obtain ⟨T, hT, hY⟩ := exists_small_unitCounitCellOf hΦ hω
  refine ⟨T, hT, _, hd, _, he, _, hf, fun Y hTY hret H hd he hf c' hc' => ?_⟩
  obtain ⟨ω', η', ε', hω', rfl, rfl, rfl⟩ := hY Y hTY
  rw [π₀_mk_edgeOf_map] at hd hc'
  rw [raise_map] at he hf
  exact ⟨ω', η', ε', hω', (mapπ₀_incl_injective (hΦ _) hret hc').symm, hd, he, hf⟩

/-- **A member of a family of morphisms with adjoints among them lies in such a family over every
retracting subdiagram above some small one.** -/
theorem HasAdjointsAmong.exists_small (hΦ : HasSupportedLevels Φ)
    {G : ∀ k, Set (SSet.π₀ ((((Φ.obj X).cells k) _⦋1⦌) _⦋0⦌))} (hG : HasAdjointsAmong G)
    {c : SSet.π₀ ((((Φ.obj X).cells j) _⦋1⦌) _⦋0⦌)} (hc : c ∈ G j) :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y, T ≤ Y → RetractsCountable Y →
      ∃ G' : ∀ k, Set (SSet.π₀ ((((Φ.obj Y.diagram).cells k) _⦋1⦌) _⦋0⦌)),
        HasAdjointsAmong G' ∧ ∀ c', mapCells (Φ.map Y.incl) j c' = c → c' ∈ G' j := by
  let E := Σ k, G k
  have step : ∀ s : E, ∃ (T : SubDiagram X) (t : Fin 6 → E), T.IsSmall ∧
      ∀ Y, T ≤ Y → RetractsCountable Y →
        ∀ H : ∀ k, Set (SSet.π₀ ((((Φ.obj X).cells k) _⦋1⦌) _⦋0⦌)),
          (∀ i, (t i).2.1 ∈ H (t i).1) → 0 < s.1 → s.1 < N →
            ∀ c', mapCells (Φ.map Y.incl) s.1 c' = s.2 →
              IsAdjointIn (fun k => mapCells (Φ.map Y.incl) k ⁻¹' H k) 1 2 2 3 c' ∧
              IsAdjointIn (fun k => mapCells (Φ.map Y.incl) k ⁻¹' H k) 2 3 1 2 c' := by
    rintro ⟨k, c, hc⟩
    by_cases hk : 0 < k ∧ k < N
    · obtain ⟨hl, hr⟩ := hG k hk.1 hk.2 c hc
      obtain ⟨T, hT, d, hd, e, he, f, hf, h⟩ := hl.exists_small hΦ
      obtain ⟨T', hT', d', hd', e', he', f', hf', h'⟩ := hr.exists_small hΦ
      exact ⟨T ⊔ T', ![⟨_, d, hd⟩, ⟨_, e, he⟩, ⟨_, f, hf⟩, ⟨_, d', hd'⟩, ⟨_, e', he'⟩,
        ⟨_, f', hf'⟩], hT.sup hT', fun Y hTY hret H hH _ _ c' hc' =>
          ⟨h Y (le_sup_left.trans hTY) hret H (hH 0) (hH 1) (hH 2) c' hc',
            h' Y (le_sup_right.trans hTY) hret H (hH 3) (hH 4) (hH 5) c' hc'⟩⟩
    · exact ⟨⊥, fun _ => ⟨k, c, hc⟩, fun _ => small_empty,
        fun _ _ _ _ _ h₀ hN => (hk ⟨h₀, hN⟩).elim⟩
  choose T t hT h using step
  let word (l : List (Fin 6)) : E := l.foldr (fun i s => t s i) ⟨j, c, hc⟩
  let H k : Set (SSet.π₀ ((((Φ.obj X).cells k) _⦋1⦌) _⦋0⦌)) := {d | ∃ l hd, word l = ⟨k, d, hd⟩}
  refine ⟨⨆ l, T (word l), isSmall_iSup fun l => hT _, fun Y hTY hret =>
    ⟨fun k => mapCells (Φ.map Y.incl) k ⁻¹' H k, ?_, ?_⟩⟩
  · rintro k hk hkN c' ⟨l, hd, hl⟩
    exact h ⟨k, _, hd⟩ Y (hl ▸ (le_iSup (fun l => T (word l)) l).trans hTY) hret H
      (fun i => ⟨i :: l, (t _ i).2.2, congrArg (t · i) hl⟩) hk hkN c' rfl
  · rintro c' rfl
    exact ⟨[], hc, rfl⟩

end Supported

section Reflect

/-- The lift to a larger universe reflects adjunctions with given unit and counit. -/
theorem unitCounitCellOf_of_ulift (Y : SimplicialObject (SimplicialObject SSet.{0}))
    {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow (Y _⦋1⦌)}
    (h : UnitCounitCellOf (uliftBisimplicial.{w} Y) (ULift.up ω) (uliftArrow η) (uliftArrow ε)) :
    UnitCounitCellOf Y ω η ε := by
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, hT, hT', hηs, hηt, hεs, hεt, hη, hε,
    hηr, hrε, hlη, hεl, ⟨z, hz, hzT⟩, ⟨z', hz', hzT'⟩⟩ := h
  obtain ⟨T, rfl⟩ := bijective_uliftArrow.{w}.2 T
  obtain ⟨T', rfl⟩ := bijective_uliftArrow.{w}.2 T'
  obtain ⟨η', rfl⟩ := bijective_uliftArrow.{w}.2 η'
  obtain ⟨ε', rfl⟩ := bijective_uliftArrow.{w}.2 ε'
  obtain ⟨lη, rfl⟩ := bijective_uliftArrow.{w}.2 lη
  obtain ⟨εl, rfl⟩ := bijective_uliftArrow.{w}.2 εl
  obtain ⟨ηr, rfl⟩ := bijective_uliftArrow.{w}.2 ηr
  obtain ⟨rε, rfl⟩ := bijective_uliftArrow.{w}.2 rε
  obtain ⟨z, rfl⟩ := bijective_uliftArrow.{w}.2 z
  obtain ⟨z', rfl⟩ := bijective_uliftArrow.{w}.2 z'
  refine ⟨T, T', η', ε', lη, εl, ηr, rε, congrArg ULift.down hTs, congrArg ULift.down hTt,
    ?_, ?_, congrArg ULift.down hηs, congrArg ULift.down hηt, congrArg ULift.down hεs,
    congrArg ULift.down hεt, ?_, ?_, isHorizontalComposite_of_ulift.{w} Y ?_,
    isHorizontalComposite_of_ulift.{w} Y ?_, isHorizontalComposite_of_ulift.{w} Y ?_,
    isHorizontalComposite_of_ulift.{w} Y ?_,
    ⟨z, (isComposite_uliftArrow_iff _ _ _).1 hz, ?_⟩,
    ⟨z', (isComposite_uliftArrow_iff _ _ _).1 hz', ?_⟩⟩
  all_goals try refine (isComposite_uliftArrow_iff.{w} _ _ _).1 ?_
  all_goals simp only [uliftArrow_map, uliftArrow_id]
  all_goals assumption

/-- The edge under a lifted arrow is the lifted edge. -/
theorem edgeClass_uliftArrow {X : SimplicialObject SSet.{0}} (v : HoArrow X) :
    (uliftArrow.{w} v).edgeClass = uliftπ₀ v.edgeClass := by
  obtain ⟨x, y, c⟩ := v
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
  have h : mapSpaceUlift.{w} X x y ≫ hoPullback.fst _ _ =
      SSet.uliftFunctor.{w}.map (hoPullback.fst _ _) :=
    (Category.assoc _ _ _).trans ((congrArg (hoPullbackUlift _ _ ≫ ·)
      ((hoPullback.map_fst ..).trans (Category.comp_id _))).trans (hoPullback.mk_fst ..))
  exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌))
    (⟨q⟩ : (SSet.uliftFunctor.{w}.obj (mapSpace X x y)) _⦋0⦌))

variable {N k : ℕ} {Z : NUpleSimplicialSpace.{0} N}

/-- Raising arrows commutes with lifting. -/
theorem raise_uliftArrow (v : HoArrow ((Z.cells k) _⦋1⦌)) :
    raise (Z := Z ⋙ SSet.uliftFunctor.{w}) (uliftArrow.{w} v).edgeClass =
      uliftπ₀ (raise v.edgeClass) := by
  rw [edgeClass_uliftArrow]
  obtain ⟨q, hq⟩ := SSet.π₀.mk_surjective v.edgeClass
  rw [← hq]
  rfl

/-- The lift reflects adjunctions with partner, unit and counit among given morphisms. -/
theorem IsAdjointIn.of_ulift
    {G : ∀ k, Set (SSet.π₀
      (((NUpleSimplicialSpace.cells k (Z ⋙ SSet.uliftFunctor.{w})) _⦋1⦌) _⦋0⦌))} {p q p' q' : Fin 5}
    {c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)}
    (h : IsAdjointIn (Z := Z ⋙ SSet.uliftFunctor.{w}) G p q p' q' (uliftπ₀ c)) :
    IsAdjointIn (fun k => {c | uliftπ₀ c ∈ G k}) p q p' q' c := by
  obtain ⟨⟨ω⟩, η, ε, hω, hc, hd, he, hf⟩ := h
  obtain ⟨η, rfl⟩ := (bijective_uliftArrow.{w} (X := (Z.cells k) _⦋1⦌)).2 η
  obtain ⟨ε, rfl⟩ := (bijective_uliftArrow.{w} (X := (Z.cells k) _⦋1⦌)).2 ε
  refine ⟨ω, η, ε, unitCounitCellOf_of_ulift _ hω, (bijective_uliftπ₀ _).1 hc, hd, ?_, ?_⟩
  · exact (congrArg (· ∈ G (k + 1)) (raise_uliftArrow η)).mp he
  · exact (congrArg (· ∈ G (k + 1)) (raise_uliftArrow ε)).mp hf

end Reflect

section Map

variable {N k : ℕ} {Z Z' : NUpleSimplicialSpace.{w} N}

/-- Maps keep adjunctions with partner, unit and counit among given morphisms. -/
theorem IsAdjointIn.map (f : Z ⟶ Z') {G : ∀ k, Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌))}
    {p q p' q' : Fin 5} {c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)} (h : IsAdjointIn G p q p' q' c) :
    IsAdjointIn (fun k => mapCells f k '' G k) p q p' q' (mapCells f k c) := by
  obtain ⟨ω, η, ε, hω, rfl, hd, he, hf⟩ := h
  exact ⟨_, _, _, hω.map (cellsMap k f), π₀_mk_edgeOf_map _ ω p q,
    ⟨_, hd, (π₀_mk_edgeOf_map _ ω p' q').symm⟩, ⟨_, he, (raise_map f η).symm⟩,
    ⟨_, hf, (raise_map f ε).symm⟩⟩

/-- Images of families of morphisms with adjoints among them have adjoints among them. -/
theorem HasAdjointsAmong.map (f : Z ⟶ Z') {G : ∀ k, Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌))}
    (h : HasAdjointsAmong G) : HasAdjointsAmong (Z := Z') fun k => mapCells f k '' G k := by
  rintro k hk hkN _ ⟨c, hc, rfl⟩
  exact ⟨(h k hk hkN c hc).1.map f, (h k hk hkN c hc).2.map f⟩

end Map

variable {n : ℕ}

/-- Maps carry the 1-morphism of an object in the bar construction to that of its image. -/
theorem mapCells_deloopingArrow {A A' : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (F : A ⟶ A') (x : (A.obj (1 : ℕ)).Obj) :
    mapCells ((deloopingSpaceFunctor n).map F) 1 (SSet.π₀.mk (deloopingArrow A x)) =
      SSet.π₀.mk (deloopingArrow A' (gammaObjMap F x)) :=
  (SSet.mapπ₀_mk _ _).trans (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) x))
    ((F.app (1 : ℕ)).naturality
      (toZero fun i : Fin n => (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ).op))

/-- **An object in a family of morphisms with adjoints among them is fully dualizable**, in any
universe. -/
theorem isFullyDualizable_of_adjointsAmong
    (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    (hC : IsSymmetricMonoidalComplete C)
    (G : ∀ k, Set (SSet.π₀ ((((deloopingSpace C).cells k) _⦋1⦌) _⦋0⦌)))
    (hG : HasAdjointsAmong G) (x : (C.obj (1 : ℕ)).Obj)
    (hx : SSet.π₀.mk (deloopingArrow C x) ∈ G 1) : IsFullyDualizable C x := by
  let X := Functor.uncurry.obj C
  let i : deloopingSpace C ⟶ barAt.obj X :=
    (deloopingSpaceFunctor (n + 1)).map (Functor.currying.unitIso.app C).hom
  obtain ⟨T₁, hT₁, h₁⟩ := (hG.map i).exists_small hasSupportedLevels_barAt ⟨_, hx, rfl⟩
  obtain ⟨T₂, hT₂, h₂⟩ := exists_small_subDiagram_mem (X := X) (ι := Unit)
    (fun _ => (((1 : ℕ), op (zeroIndex (n + 1))), op ⦋0⦌)) fun _ => x
  obtain ⟨Y, hTY, hY, hret⟩ := exists_small_retractsCountable_gamma (T₁ ⊔ T₂) (hT₁.sup hT₂)
  obtain ⟨Z, ⟨e⟩, hZ, -⟩ := exists_target_iso_liftGamma Y.curried hY.small_curried
    (hret.isSymmetricMonoidalComplete_curried hC)
  obtain ⟨G', hG', hc⟩ := h₁ Y (le_sup_left.trans hTY) hret
  let y : NUpleSimplicialSpace.Obj (Y.curried.obj (1 : ℕ)) := ⟨x, hTY _ (by
    rw [Subfunctor.max_obj]
    exact Or.inr (h₂ ()))⟩
  let j : deloopingSpace Y.curried ⟶ deloopingSpace Z ⋙ SSet.uliftFunctor.{w} :=
    (deloopingSpaceFunctor (n + 1)).map e.inv
  let z : (Z.obj (1 : ℕ)).Obj := (gammaObjMap e.inv y).down
  have hz : gammaObjMap (e.hom ≫ Y.curriedIncl) (ULift.up z) = x := by
    change gammaObjMap (e.inv ≫ e.hom ≫ Y.curriedIncl) y = x
    rw [Iso.inv_hom_id_assoc]
    rfl
  have hfd : IsFullyDualizable Z z := by
    refine CobordismLurie.DualizablePart.isFullyDualizable_of_adjointsAmong Z hZ
      (fun k => {c | uliftπ₀ c ∈ mapCells j k '' G' k})
      (hasAdjointsAmong_iff.1 fun k hk hkn c hc => ?_) z ?_
    · exact ⟨(hG'.map j k hk hkn _ hc).1.of_ulift, (hG'.map j k hk hkn _ hc).2.of_ulift⟩
    · exact ⟨SSet.π₀.mk (deloopingArrow Y.curried y),
        hc _ ((mapCells_deloopingArrow (Functor.curry.map Y.incl) y).trans
          (mapCells_deloopingArrow (Functor.currying.unitIso.app C).hom x).symm),
        mapCells_deloopingArrow e.inv y⟩
  exact hz ▸ isFullyDualizable_map (e.hom ≫ Y.curriedIncl) (isFullyDualizable_liftGamma hZ hfd)

end StandardForms.AnySize
