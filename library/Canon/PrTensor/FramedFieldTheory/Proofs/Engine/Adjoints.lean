/-
Adjoints in pure subdiagrams.
-/
import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Arrows

/-!
# Adjoints in pure subdiagrams

An adjunction at the whole diagram holds at all large countable stages, and a large stage maps
to a pure subdiagram fixing a given 1-morphism. So pure subdiagrams of a diagram with duals have
duals.

## Main results

* `BraidedDualizability.FFTEngine.hasDuals_sub`
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat

namespace BraidedDualizability.FFTEngine

variable {n : ℕ} {X : Diagram.{v} n}

section Iso

variable {F : Diagram.{v} n ⥤ SimplicialObject SSet.{v}}
  (hF : ∀ j, IsSupportedSpace (F ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{v}).obj j))

theorem map_ι_map (T₀ T : Stage X) (h : T₀ ≤ T) (u : HoArrow (F.obj T₀.obj)) :
    (u.map (F.map (Stage.map h))).map (F.map T.ι) = u.map (F.map T₀.ι) := by
  rw [HoArrow.map_map, ← F.map_comp]
  rfl

include hF in
theorem injective_map_ι (T : Stage X) :
    Function.Injective (((F.map T.ι).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  have := mono_app_map_ι hF T
  exact app_injective_of_mono _ _

include hF in
/-- An arrow of a stage that is invertible at the whole diagram is invertible at all large
stages. -/
theorem eventually_isIso (hX : ∀ j, SSet.KanComplex ((F.obj X).obj j)) {T₀ : Stage X}
    {u : HoArrow (F.obj T₀.obj)} (h : (u.map (F.map T₀.ι)).IsIso) :
    ∀ᶠ T : Stage X in Filter.atTop, ∀ hT : T₀ ≤ T, (u.map (F.map (Stage.map hT))).IsIso := by
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := h
  obtain ⟨T₁, h₁, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := ((Filter.eventually_ge_atTop T₀).and
    ((eventually_exists_map_eq hF v).and (eventually_exists_map_eq hF v'))).exists
  filter_upwards [Filter.eventually_ge_atTop T₁,
    eventually_isComposite hF hX (u := u.map (F.map (Stage.map h₁))) (v := a)
      (w := HoArrow.id (u.map (F.map (Stage.map h₁))).src)
      (by rw [map_ι_map, HoArrow.map_id_arrow]; convert hv using 2
          exact congrArg HoArrow.src (map_ι_map T₀ T₁ h₁ u)),
    eventually_isComposite hF hX (u := b) (v := u.map (F.map (Stage.map h₁)))
      (w := HoArrow.id (u.map (F.map (Stage.map h₁))).tgt)
      (by rw [map_ι_map, HoArrow.map_id_arrow]; convert hv' using 2
          exact congrArg HoArrow.tgt (map_ι_map T₀ T₁ h₁ u))] with T hT₁ c c' hT
  have e : (u.map (F.map (Stage.map h₁))).map (F.map (Stage.map hT₁)) =
      u.map (F.map (Stage.map hT)) := by
    rw [HoArrow.map_map, ← F.map_comp]
    rfl
  have c := c hT₁
  have c' := c' hT₁
  rw [e, HoArrow.map_id_arrow, ← HoArrow.src_map, e] at c
  rw [e, HoArrow.map_id_arrow, ← HoArrow.tgt_map, e] at c'
  exact ⟨⟨_, c⟩, ⟨_, c'⟩⟩

end Iso

variable {G : Diagram.{v} n ⥤ SimplicialObject (SimplicialObject SSet.{v})}
  (hG : ∀ a b, IsSupportedSpace (G ⋙ (evaluation SimplexCategoryᵒᵖ (SimplicialObject SSet.{v})).obj a
    ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{v}).obj b))
  (hX : ∀ a b, SSet.KanComplex (((G.obj X).obj a).obj b))

/-- The simplicial space in a degree of the first direction. -/
abbrev slot (G : Diagram.{v} n ⥤ SimplicialObject (SimplicialObject SSet.{v}))
    (a : SimplexCategoryᵒᵖ) : Diagram.{v} n ⥤ SimplicialObject SSet.{v} :=
  G ⋙ (evaluation SimplexCategoryᵒᵖ (SimplicialObject SSet.{v})).obj a

include hG hX in
/-- An adjunction cell of a stage at the whole diagram is one at all large stages. -/
theorem eventually_isAdjunctionCell {T₀ : Stage X} (ω : (((G.obj T₀.obj) _⦋4⦌) _⦋0⦌) _⦋0⦌)
    (h : AdmitsAdjoints.IsAdjunctionCell (G.obj X)
      ((((G.map T₀.ι).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)) :
    ∀ᶠ T : Stage X in Filter.atTop, ∀ hT : T₀ ≤ T, AdmitsAdjoints.IsAdjunctionCell (G.obj T.obj)
      ((((G.map (Stage.map hT)).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) := by
  obtain ⟨A', B', C', D', U', U₁', hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hUs, hUt, hU, hU', hA,
    hB, hC, hD, hu, hv, ⟨z', hz, hz'⟩, ⟨w', hw, hw'⟩⟩ :=
    (unitCounitCell_iff_adjunctionArrows _).1 h
  have F₁ := hG (op ⦋1⦌)
  have F₂ := hG (op ⦋2⦌)
  obtain ⟨T₁, h₁, ⟨A, rfl⟩, ⟨B, rfl⟩, ⟨C, rfl⟩, ⟨D, rfl⟩, ⟨U, rfl⟩, ⟨U₁, rfl⟩, ⟨z, rfl⟩,
      ⟨w, rfl⟩⟩ := ((Filter.eventually_ge_atTop T₀).and
    ((eventually_exists_map_eq (F := slot G _) F₂ A').and
    ((eventually_exists_map_eq (F := slot G _) F₂ B').and
    ((eventually_exists_map_eq (F := slot G _) F₂ C').and
    ((eventually_exists_map_eq (F := slot G _) F₂ D').and
    ((eventually_exists_map_eq (F := slot G _) F₂ U').and
    ((eventually_exists_map_eq (F := slot G _) F₂ U₁').and
    ((eventually_exists_map_eq (F := slot G _) F₁ z').and
    (eventually_exists_map_eq (F := slot G _) F₁ w'))))))))).exists
  let φ := G.map T₁.ι
  let ω₁ := ((((G.map (Stage.map h₁)).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
  have hω : (((G.map T₀.ι).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω =
      ((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₁ := by
    rw [show G.map T₀.ι = G.map (Stage.map h₁) ≫ φ from G.map_comp (Stage.map h₁) T₁.ι]
    rfl
  have i₁ := injective_map_ι (F := slot G _) F₁ T₁
  have i₂ := injective_map_ι (F := slot G _) F₂ T₁
  rw [hω] at hAs hAt hBs hBt hCs hCt hDs hDt hUs hUt hA hB hC hD hz' hw'
  simp only [triangleOf_map] at hAs hAt hBs hBt hCs hCt hDs hDt hUs hUt
  simp only [edgeOf_map] at hA hB hC hD hz' hw'
  have hδ : ∀ (u : HoArrow ((G.obj T₁.obj) _⦋2⦌)) (i : Fin 3),
      (u.map (φ.app (op ⦋2⦌))).map ((G.obj X).δ i) =
        (u.map ((G.obj T₁.obj).δ i)).map (φ.app (op ⦋1⦌)) :=
    fun u i => HoArrow.map_map_op φ (SimplexCategory.δ i) u
  have hσ : ∀ u : HoArrow ((G.obj T₁.obj) _⦋1⦌),
      ((u.map (φ.app (op ⦋1⦌))).map ((G.obj X).δ 1)).map ((G.obj X).σ 0) =
        ((u.map ((G.obj T₁.obj).δ 1)).map ((G.obj T₁.obj).σ 0)).map (φ.app (op ⦋1⦌)) := fun u =>
    (congrArg (HoArrow.map ((G.obj X).σ 0)) (HoArrow.map_map_op φ (SimplexCategory.δ 1) u :
      (u.map (φ.app (op ⦋1⦌))).map ((G.obj X).δ 1) =
        (u.map ((G.obj T₁.obj).δ 1)).map (φ.app (op ⦋0⦌)))).trans
      (HoArrow.map_map_op φ (SimplexCategory.σ 0) _)
  change (A.map (φ.app (op ⦋2⦌))).map _ = _ at hA
  change (B.map (φ.app (op ⦋2⦌))).map _ = _ at hB
  change (C.map (φ.app (op ⦋2⦌))).map _ = _ at hC
  change (D.map (φ.app (op ⦋2⦌))).map _ = _ at hD
  change HoArrow.IsComposite ((((U₁.map (φ.app (op ⦋2⦌))).map _).map _).map _)
    ((C.map (φ.app (op ⦋2⦌))).map _) ((A.map (φ.app (op ⦋2⦌))).map _) at hu
  change HoArrow.IsComposite ((U₁.map (φ.app (op ⦋2⦌))).map _)
    ((D.map (φ.app (op ⦋2⦌))).map _) ((B.map (φ.app (op ⦋2⦌))).map _) at hv
  change HoArrow.IsComposite ((A.map (φ.app (op ⦋2⦌))).map _)
    ((B.map (φ.app (op ⦋2⦌))).map _) (z.map (φ.app (op ⦋1⦌))) at hz
  change HoArrow.IsComposite ((U.map (φ.app (op ⦋2⦌))).map _) (z.map (φ.app (op ⦋1⦌))) _ at hz'
  change HoArrow.IsComposite ((C.map (φ.app (op ⦋2⦌))).map _)
    ((D.map (φ.app (op ⦋2⦌))).map _) (w.map (φ.app (op ⦋1⦌))) at hw
  change HoArrow.IsComposite (w.map (φ.app (op ⦋1⦌))) ((U₁.map (φ.app (op ⦋2⦌))).map _) _ at hw'
  rw [hδ, ← HoArrow.map_id_arrow] at hA hB hC hD
  simp only [hδ, hσ] at hu hv hz hw hz' hw'
  rw [← HoArrow.map_id_arrow] at hz' hw'
  rw [HoArrow.src_map, ← HoArrow.map_id_arrow] at hU
  rw [HoArrow.tgt_map, ← HoArrow.map_id_arrow] at hU'
  filter_upwards [Filter.eventually_ge_atTop T₁,
    eventually_map_eq (F := slot G _) F₁ (hX _) hA, eventually_map_eq (F := slot G _) F₁ (hX _) hB,
    eventually_map_eq (F := slot G _) F₁ (hX _) hC, eventually_map_eq (F := slot G _) F₁ (hX _) hD,
    eventually_isComposite (F := slot G _) F₂ (hX _) hU,
    eventually_isComposite (F := slot G _) F₂ (hX _) hU',
    eventually_isComposite (F := slot G _) F₁ (hX _) hu,
    eventually_isComposite (F := slot G _) F₁ (hX _) hv,
    eventually_isComposite (F := slot G _) F₁ (hX _) hz,
    eventually_isComposite (F := slot G _) F₁ (hX _) hz',
    eventually_isComposite (F := slot G _) F₁ (hX _) hw,
    eventually_isComposite (F := slot G _) F₁ (hX _) hw']
    with T hT₁ eA eB eC eD cU cU' cu cv cz cz' cw cw' hT
  let ψ := G.map (Stage.map hT₁)
  have hωT : (((G.map (Stage.map hT)).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω =
      ((ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₁ := by
    rw [show G.map (Stage.map hT) = G.map (Stage.map h₁) ≫ ψ from
      G.map_comp (Stage.map h₁) (Stage.map hT₁)]
    rfl
  have hψδ : ∀ (u : HoArrow ((G.obj T₁.obj) _⦋2⦌)) (i : Fin 3),
      (u.map (ψ.app (op ⦋2⦌))).map ((G.obj T.obj).δ i) =
        (u.map ((G.obj T₁.obj).δ i)).map (ψ.app (op ⦋1⦌)) :=
    fun u i => HoArrow.map_map_op ψ (SimplexCategory.δ i) u
  have hψσ : ∀ u : HoArrow ((G.obj T₁.obj) _⦋1⦌),
      ((u.map (ψ.app (op ⦋1⦌))).map ((G.obj T.obj).δ 1)).map ((G.obj T.obj).σ 0) =
        ((u.map ((G.obj T₁.obj).δ 1)).map ((G.obj T₁.obj).σ 0)).map (ψ.app (op ⦋1⦌)) := fun u =>
    (congrArg (HoArrow.map ((G.obj T.obj).σ 0)) (HoArrow.map_map_op ψ (SimplexCategory.δ 1) u :
      (u.map (ψ.app (op ⦋1⦌))).map ((G.obj T.obj).δ 1) =
        (u.map ((G.obj T₁.obj).δ 1)).map (ψ.app (op ⦋0⦌)))).trans
      (HoArrow.map_map_op ψ (SimplexCategory.σ 0) _)
  rw [hωT]
  refine (unitCounitCell_iff_adjunctionArrows _).2 ?_
  simp only [triangleOf_map, edgeOf_map]
  refine ⟨A.map (ψ.app (op ⦋2⦌)), B.map (ψ.app (op ⦋2⦌)), C.map (ψ.app (op ⦋2⦌)),
    D.map (ψ.app (op ⦋2⦌)), U.map (ψ.app (op ⦋2⦌)), U₁.map (ψ.app (op ⦋2⦌)),
    congrArg _ (i₂ hAs), congrArg _ (i₂ hAt), congrArg _ (i₂ hBs), congrArg _ (i₂ hBt),
    congrArg _ (i₂ hCs), congrArg _ (i₂ hCt), congrArg _ (i₂ hDs), congrArg _ (i₂ hDt),
    congrArg _ (i₂ hUs), congrArg _ (i₂ hUt), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨z.map (ψ.app (op ⦋1⦌)), ?_, ?_⟩, ⟨w.map (ψ.app (op ⦋1⦌)), ?_, ?_⟩⟩
  all_goals simp only [hψδ, hψσ, HoArrow.src_map, HoArrow.tgt_map, ← HoArrow.map_id_arrow]
  exacts [cU hT₁, cU' hT₁, eA hT₁, eB hT₁, eC hT₁, eD hT₁, cu hT₁, cv hT₁, cz hT₁, cz' hT₁,
    cw hT₁, cw' hT₁]

include hG hX in
/-- An adjoint pair at the whole diagram is, for lifts of its two morphisms, one at all large
stages. -/
theorem eventually_isAdjointPair {T₀ : Stage X} (l r : (((G.obj T₀.obj) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (h : AdmitsAdjoints.IsAdjointPair (G.obj X)
      ((((G.map T₀.ι).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      ((((G.map T₀.ι).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r)) :
    ∀ᶠ T : Stage X in Filter.atTop, ∀ hT : T₀ ≤ T, AdmitsAdjoints.IsAdjointPair (G.obj T.obj)
      ((((G.map (Stage.map hT)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      ((((G.map (Stage.map hT)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r) := by
  obtain ⟨ω', hω, ⟨e', he, hes, het⟩, ⟨d', hd, hds, hdt⟩⟩ := h
  have F₁ := hG (op ⦋1⦌)
  obtain ⟨T₁, h₁, ⟨ω, rfl⟩, ⟨e, rfl⟩, ⟨d, rfl⟩⟩ := ((Filter.eventually_ge_atTop T₀).and
    ((eventually_lift_point (hG (op ⦋4⦌) (op ⦋0⦌)) ω').and
    ((eventually_exists_map_eq (F := slot G _) F₁ e').and
    (eventually_exists_map_eq (F := slot G _) F₁ d')))).exists
  let φ := G.map T₁.ι
  have i₁ := injective_map_ι (F := slot G _) F₁ T₁
  rw [show G.map T₀.ι = G.map (Stage.map h₁) ≫ φ from G.map_comp (Stage.map h₁) T₁.ι] at hes hds
  change (e.map (φ.app (op ⦋1⦌))).tgt =
    edgeOf (G.obj X) (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 1 2 at het
  change (d.map (φ.app (op ⦋1⦌))).tgt =
    edgeOf (G.obj X) (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 2 3 at hdt
  rw [edgeOf_map] at het hdt
  filter_upwards [Filter.eventually_ge_atTop T₁, eventually_isAdjunctionCell hG hX ω hω,
    eventually_isIso (F := slot G _) F₁ (hX _) he, eventually_isIso (F := slot G _) F₁ (hX _) hd]
    with T hT₁ cω ce cd hT
  let ψ := G.map (Stage.map hT₁)
  rw [show G.map (Stage.map hT) = G.map (Stage.map h₁) ≫ ψ from
    G.map_comp (Stage.map h₁) (Stage.map hT₁)]
  refine ⟨_, cω hT₁, ⟨_, ce hT₁, congrArg _ (i₁ hes), ?_⟩, ⟨_, cd hT₁, congrArg _ (i₁ hds), ?_⟩⟩
  · exact (congrArg _ (i₁ het)).trans (edgeOf_map ψ ω 1 2).symm
  · exact (congrArg _ (i₁ hdt)).trans (edgeOf_map ψ ω 2 3).symm

/-- A map of bisimplicial spaces carries adjoint pairs to adjoint pairs. -/
theorem isAdjointPair_map {Y Y' : SimplicialObject (SimplicialObject SSet.{v})} (φ : Y ⟶ Y')
    {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    AdmitsAdjoints.IsAdjointPair Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, ⟨d, hd, hds, hdt⟩⟩ := h
  exact ⟨_, UnitCounitCell.map φ hω,
    ⟨e.map (φ.app (op ⦋1⦌)), he.map _, congrArg _ hes,
      (congrArg _ het).trans (edgeOf_map φ ω 1 2).symm⟩,
    ⟨d.map (φ.app (op ⦋1⦌)), hd.map _, congrArg _ hds,
      (congrArg _ hdt).trans (edgeOf_map φ ω 2 3).symm⟩⟩

variable {B : Set (El X)} (hB : IsPureSet B)

include hG hX hB in
/-- A 1-morphism of a pure subdiagram has both adjoints when its image has. -/
theorem exists_isAdjointPair_sub (f : (((G.obj (sub B hB.isClosedSet)) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (h : (∃ l, AdmitsAdjoints.IsAdjointPair (G.obj X) l
        ((((G.map (subι B hB.isClosedSet)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)) ∧
      ∃ r, AdmitsAdjoints.IsAdjointPair (G.obj X)
        ((((G.map (subι B hB.isClosedSet)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) r) :
    (∃ l, AdmitsAdjoints.IsAdjointPair (G.obj (sub B hB.isClosedSet)) l f) ∧
      ∃ r, AdmitsAdjoints.IsAdjointPair (G.obj (sub B hB.isClosedSet)) f r := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := h
  have hΦ := hG (op ⦋1⦌) (op ⦋0⦌)
  obtain ⟨T₀, ⟨l₀, rfl⟩, ⟨r₀, rfl⟩, ⟨f₀, hf₀⟩⟩ := ((eventually_lift_point hΦ l).and
    ((eventually_lift_point hΦ r).and (eventually_lift_point hΦ
      ((((G.map (subι B hB.isClosedSet)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)))).exists
  rw [← hf₀] at hl hr
  obtain ⟨T, hT, cl, cr, ρ, hρ⟩ := ((Filter.eventually_ge_atTop T₀).and
    ((eventually_isAdjointPair hG hX l₀ f₀ hl).and
    ((eventually_isAdjointPair hG hX f₀ r₀ hr).and
    (Stage.eventually_exists_retraction (hΦ _ (countable_stdSimplex_obj _)) hB
      (SSet.yonedaEquiv.symm f))))).exists
  let a := (((G.map (Stage.map hT)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f₀
  have ha : (((G.map ρ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) a = f := by
    have e := hρ (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.injective ?_)
    · have e' := (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv e)
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e'
    · refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine Eq.trans ?_ hf₀
      exact (congrArg (fun α => ((α.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f₀)
        (G.map_comp (Stage.map hT) T.ι)).symm
  have c₁ := isAdjointPair_map (G.map ρ) (cl hT)
  have c₂ := isAdjointPair_map (G.map ρ) (cr hT)
  rw [ha] at c₁ c₂
  exact ⟨⟨_, c₁⟩, ⟨_, c₂⟩⟩

omit hG hX

/-- The cells of a value, as a functor of diagrams. -/
abbrev cellsOf (m : SegalGamma) (j : ℕ) :
    Diagram.{v} n ⥤ SimplicialObject (SimplicialObject SSet.{v}) :=
  (evaluation SegalGamma (NUpleSimplicialSpace.{v} n)).obj m ⋙
    (Functor.whiskeringLeft _ _ _).obj
      ((prodOpEquiv SimplexCategory).inverse ⋙ (cellIndexFunctor j n).op) ⋙ Functor.curry

/-- The cells of the bar construction, as a functor of diagrams. -/
abbrev cellsBar (n : ℕ) : Diagram.{v} n ⥤ SimplicialObject (SimplicialObject SSet.{v}) :=
  deloopingSpaceFunctor n ⋙ (Functor.whiskeringLeft _ _ _).obj
      ((prodOpEquiv SimplexCategory).inverse ⋙ (cellIndexFunctor 1 n.succ).op) ⋙ Functor.curry

include hB in
/-- A pure subdiagram of a diagram of Kan complexes with duals has duals. -/
theorem hasDuals_sub (hK : ∀ m K, SSet.KanComplex ((X.obj m).obj K)) (h : HasDuals X) :
    HasDuals (sub B hB.isClosedSet) := by
  refine ⟨fun f => ?_, fun j hj hjn f => ?_⟩
  · exact exists_isAdjointPair_sub (G := cellsBar n)
      (fun a b => IsSupportedSpace.of_iso (isSupportedSpace_level _ _) (Iso.refl _))
      (fun a b => hK _ _) hB f (h.1 _)
  · exact exists_isAdjointPair_sub (G := cellsOf (1 : ℕ) j)
      (fun a b => IsSupportedSpace.of_iso (isSupportedSpace_level _ _) (Iso.refl _))
      (fun a b => hK _ _) hB f (h.2 j hj hjn _)

end BraidedDualizability.FFTEngine
