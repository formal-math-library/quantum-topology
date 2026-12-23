/-
Duals along bijective families of maps of two universes.
-/
import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Diagram

/-!
# Duals along bijective families of maps of two universes

A natural family of maps of simplicial sets of two universes acts on the arrows of homotopy
categories and keeps composition, so it carries adjunctions to adjunctions. Along a bijective
family a Γ-object has duals when the other has.

## Main results

* `BraidedDualizability.FFTEngine.hasDuals_of_families`
-/

universe a b

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat
open BraidedDualizability.BrTensModel.Small

namespace BraidedDualizability.FFTEngine

section Point

variable {K : SSet.{a}} {K' : SSet.{b}}

/-- A family commutes with the constant maps at corresponding points. -/
theorem commutes_constPoint (S : UHom K K') (x : K _⦋0⦌) :
    (UHom.simplex ⦋0⦌).Commutes S (SSet.const x) (SSet.const (S.app _ x)) :=
  fun _ _ => S.naturality _ x

/-- The action of a family on path components. -/
noncomputable def π₀Map (S : UHom K K') : SSet.π₀ K → SSet.π₀ K' :=
  SSet.π₀.lift (fun z => SSet.π₀.mk (S.app _ z)) fun _ _ e => SSet.π₀.sound
    (SSet.Edge.mk (S.app _ e.edge) ((S.naturality _ _).symm.trans (congrArg _ e.src_eq))
      ((S.naturality _ _).symm.trans (congrArg _ e.tgt_eq)))

theorem π₀Map_mk (S : UHom K K') (z : K _⦋0⦌) :
    π₀Map S (SSet.π₀.mk z) = SSet.π₀.mk (S.app _ z) :=
  SSet.π₀.lift_mk _ _ _

end Point

section Arrows

variable {X X' : SimplicialObject SSet.{a}} {Y Y' : SimplicialObject SSet.{b}}

/-- The image of an object under a family. -/
abbrev pt (T : UTrans X Y) (x : (X _⦋0⦌) _⦋0⦌) : (Y _⦋0⦌) _⦋0⦌ :=
  (T.app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- The family on a space of arrows. -/
noncomputable def mapFamily (T : UTrans X Y) {x y : (X _⦋0⦌) _⦋0⦌} {x₁ y₁ : (Y _⦋0⦌) _⦋0⦌}
    (hx : pt T x = x₁) (hy : pt T y = y₁) : UHom (mapSpace X x y) (mapSpace Y x₁ y₁) :=
  UHom.fibreProduct (Sx := T.app (op ⦋1⦌)) (Sy := UHom.simplex ⦋0⦌)
    (Sz := (T.app (op ⦋0⦌)).tensor (T.app (op ⦋0⦌)))
    (fun m p => Prod.ext (T.natural _ m p) (T.natural _ m p))
    (fun m p => Prod.ext ((commutes_constPoint _ x m p).trans (by subst hx; rfl))
      ((commutes_constPoint _ y m p).trans (by subst hy; rfl)))

/-- The family on a space of composition witnesses. -/
noncomputable def compFamily (T : UTrans X Y) (x y z : (X _⦋0⦌) _⦋0⦌) :
    UHom (compSpace X x y z) (compSpace Y (pt T x) (pt T y) (pt T z)) :=
  UHom.fibreProduct (Sx := T.app (op ⦋2⦌)) (Sy := UHom.simplex ⦋0⦌)
    (Sz := (T.app (op ⦋0⦌)).tensor ((T.app (op ⦋0⦌)).tensor (T.app (op ⦋0⦌))))
    (fun m p => Prod.ext (T.natural _ m p) (Prod.ext (T.natural _ m p) (T.natural _ m p)))
    (fun m p => Prod.ext (commutes_constPoint _ x m p)
      (Prod.ext (commutes_constPoint _ y m p) (commutes_constPoint _ z m p)))

/-- The action of a family on arrows of homotopy categories. -/
noncomputable def hoMap (T : UTrans X Y) (u : HoArrow X) : HoArrow Y :=
  ⟨_, _, π₀Map (mapFamily T rfl rfl) u.2.2⟩

theorem hoMap_eq (T : UTrans X Y) {x y : (X _⦋0⦌) _⦋0⦌} {x₁ y₁ : (Y _⦋0⦌) _⦋0⦌}
    (hx : pt T x = x₁) (hy : pt T y = y₁) (p : (mapSpace X x y) _⦋0⦌) :
    hoMap T ⟨x, y, SSet.π₀.mk p⟩ = ⟨x₁, y₁, SSet.π₀.mk ((mapFamily T hx hy).app _ p)⟩ := by
  subst hx hy
  change (⟨_, _, π₀Map (mapFamily T rfl rfl) (SSet.π₀.mk p)⟩ : HoArrow Y) = _
  rw [π₀Map_mk]

/-- The action commutes with maps that the families commute with. -/
theorem hoMap_map {T : UTrans X Y} {T' : UTrans X' Y'} {φ : X ⟶ X'} {ψ : Y ⟶ Y'}
    (h : T.Commutes T' φ ψ) (u : HoArrow X) :
    hoMap T' (u.map φ) = (hoMap T u).map ψ := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  change hoMap T' ⟨_, _, SSet.mapπ₀ _ (SSet.π₀.mk p)⟩ = _
  rw [SSet.mapπ₀_mk, hoMap_eq T' (h _ _ x) (h _ _ y), hoMap_eq T rfl rfl]
  change _ = (⟨_, _, SSet.mapπ₀ _ (SSet.π₀.mk _)⟩ : HoArrow Y')
  rw [SSet.mapπ₀_mk]
  refine congrArg (fun q => (⟨_, _, SSet.π₀.mk q⟩ : HoArrow Y')) ?_
  refine UHom.commutes_map _ _ _ _ _ _ _ _ (h _) (UHom.Commutes.id _) ?_ _ p
  exact fun m q => Prod.ext (h _ m q.1) (h _ m q.2)

/-- The action keeps identities. -/
theorem hoMap_id (T : UTrans X Y) (x : (X _⦋0⦌) _⦋0⦌) :
    hoMap T (HoArrow.id x) = HoArrow.id (pt T x) := by
  rw [HoArrow.id, hoMap_eq T rfl rfl]
  refine congrArg (fun q => (⟨_, _, SSet.π₀.mk q⟩ : HoArrow Y)) ?_
  refine UHom.app_yonedaEquiv (UHom.commutes_lift _ _ _ _ ?_ (UHom.Commutes.id _))
  intro m p
  refine ((commutes_constPoint (T.app (op ⦋1⦌)) _ m p)).trans ?_
  rw [show ((T.app (op ⦋1⦌)).app (op ⦋0⦌)) ((X.σ 0).app (op ⦋0⦌) x) =
    (Y.σ 0).app (op ⦋0⦌) (pt T x) from T.natural _ _ x]

/-- The action keeps composition. -/
theorem isComposite_hoMap (T : UTrans X Y) {u v w : HoArrow X}
    (h : HoArrow.IsComposite u v w) :
    HoArrow.IsComposite (hoMap T u) (hoMap T v) (hoMap T w) := by
  obtain ⟨x, y, z, u', v', w', ⟨t, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
  refine ⟨pt T x, pt T y, pt T z, _, _, _, ⟨(compFamily T x y z).app _ t, rfl, rfl, rfl⟩,
    ?_, ?_, ?_⟩
  all_goals
    rw [hoMap_eq T rfl rfl]
    refine congrArg (fun q => (⟨_, _, SSet.π₀.mk q⟩ : HoArrow Y)) ?_
    refine UHom.commutes_map _ _ _ _ _ _ _ _ (T.natural _) (UHom.Commutes.id _) ?_ _ t
    exact fun _ _ => rfl

theorem isIso_hoMap (T : UTrans X Y) {u : HoArrow X} (h : u.IsIso) : (hoMap T u).IsIso := by
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := h
  have hv := isComposite_hoMap T hv
  have hv' := isComposite_hoMap T hv'
  rw [hoMap_id] at hv hv'
  exact ⟨⟨_, hv⟩, ⟨_, hv'⟩⟩

end Arrows

section Bisimplicial

variable {Y : SimplicialObject (SimplicialObject SSet.{a})}
  {Y' : SimplicialObject (SimplicialObject SSet.{b})} (T : ∀ i, UTrans (Y.obj i) (Y'.obj i))
  (hT : ∀ {i i' : SimplexCategoryᵒᵖ} (φ : i ⟶ i'), (T i).Commutes (T i') (Y.map φ) (Y'.map φ))

include hT

/-- A family of bisimplicial spaces carries adjunction cells to adjunction cells. -/
theorem isAdjunctionCell_families {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjunctionCell Y ω) :
    AdmitsAdjoints.IsAdjunctionCell Y' (pt (T (op ⦋4⦌)) ω) := by
  obtain ⟨A, B, C, D, U, U₁, hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hUs, hUt, hU, hU', hA, hB,
    hC, hD, hu, hv, ⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := (unitCounitCell_iff_adjunctionArrows ω).1 h
  refine (unitCounitCell_iff_adjunctionArrows _).2 ?_
  have tri : ∀ i j k : Fin 5, pt (T (op ⦋2⦌)) (triangleOf Y ω i j k) =
      triangleOf Y' (pt (T (op ⦋4⦌)) ω) i j k := fun i j k => hT _ _ _ ω
  have edge : ∀ i j : Fin 5, pt (T (op ⦋1⦌)) (edgeOf Y ω i j) =
      edgeOf Y' (pt (T (op ⦋4⦌)) ω) i j := fun i j => hT _ _ _ ω
  have hδ : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3),
      (hoMap (T (op ⦋2⦌)) u).map (Y'.δ i) = hoMap (T (op ⦋1⦌)) (u.map (Y.δ i)) :=
    fun u _ => (hoMap_map (hT _) u).symm
  have hσ : ∀ u : HoArrow (Y _⦋1⦌), ((hoMap (T (op ⦋1⦌)) u).map (Y'.δ 1)).map (Y'.σ 0) =
      hoMap (T (op ⦋1⦌)) ((u.map (Y.δ 1)).map (Y.σ 0)) := fun u => by
    rw [hoMap_map (φ := Y.σ 0) (ψ := Y'.σ 0) (hT _),
      hoMap_map (φ := Y.δ 1) (ψ := Y'.δ 1) (hT _)]
  refine ⟨hoMap (T _) A, hoMap (T _) B, hoMap (T _) C, hoMap (T _) D, hoMap (T _) U,
    hoMap (T _) U₁, (congrArg _ hAs).trans (tri _ _ _), (congrArg _ hAt).trans (tri _ _ _),
    (congrArg _ hBs).trans (tri _ _ _), (congrArg _ hBt).trans (tri _ _ _),
    (congrArg _ hCs).trans (tri _ _ _), (congrArg _ hCt).trans (tri _ _ _),
    (congrArg _ hDs).trans (tri _ _ _), (congrArg _ hDt).trans (tri _ _ _),
    (congrArg _ hUs).trans (tri _ _ _), (congrArg _ hUt).trans (tri _ _ _), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ⟨hoMap (T _) z, ?_, ?_⟩, ⟨hoMap (T _) w, ?_, ?_⟩⟩
  · have := isComposite_hoMap (T (op ⦋2⦌)) hU
    rwa [hoMap_id] at this
  · have := isComposite_hoMap (T (op ⦋2⦌)) hU'
    rwa [hoMap_id] at this
  · rw [hδ, hA, hoMap_id, edge]
  · rw [hδ, hB, hoMap_id, edge]
  · rw [hδ, hC, hoMap_id, edge]
  · rw [hδ, hD, hoMap_id, edge]
  · simp only [hδ, hσ]
    exact isComposite_hoMap _ hu
  · simp only [hδ]
    exact isComposite_hoMap _ hv
  · simp only [hδ]
    exact isComposite_hoMap _ hz
  · simp only [hδ, ← edge, ← hoMap_id]
    exact isComposite_hoMap _ hz'
  · simp only [hδ]
    exact isComposite_hoMap _ hw
  · simp only [hδ, ← edge, ← hoMap_id]
    exact isComposite_hoMap _ hw'

/-- A family of bisimplicial spaces carries adjoint pairs to adjoint pairs. -/
theorem isAdjointPair_families {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    AdmitsAdjoints.IsAdjointPair Y' (pt (T (op ⦋1⦌)) l) (pt (T (op ⦋1⦌)) r) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, ⟨d, hd, hds, hdt⟩⟩ := h
  exact ⟨_, isAdjunctionCell_families T hT hω,
    ⟨_, isIso_hoMap _ he, congrArg _ hes, (congrArg _ het).trans (hT _ _ _ ω)⟩,
    ⟨_, isIso_hoMap _ hd, congrArg _ hds, (congrArg _ hdt).trans (hT _ _ _ ω)⟩⟩

end Bisimplicial

section NUple

variable {N : ℕ} {X : NUpleSimplicialSpace.{a} N} {X' : NUpleSimplicialSpace.{b} N}
  (T : UTrans X X')

/-- The families on the bisimplicial spaces of cells. -/
def cellsFamily (j : ℕ) (i : SimplexCategoryᵒᵖ) :
    UTrans ((X.cells j).obj i) ((X'.cells j).obj i) where
  app _ := T.app _
  natural _ := T.natural _

/-- A bijective family carries adjoints of cells. -/
theorem admitsAdjoints_families (hT : T.IsBijective) {j : ℕ} (h : AdmitsAdjoints j X) :
    AdmitsAdjoints j X' := fun f => by
  obtain ⟨g, hg⟩ := (hT _ _).2 f
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := h g
  have hc : ∀ {i i' : SimplexCategoryᵒᵖ} (φ : i ⟶ i'),
      (cellsFamily T j i).Commutes (cellsFamily T j i') ((X.cells j).map φ) ((X'.cells j).map φ) :=
    fun φ i m x => T.natural _ m x
  have c₁ := isAdjointPair_families (cellsFamily T j) hc hl
  have c₂ := isAdjointPair_families (cellsFamily T j) hc hr
  refine ⟨⟨pt (cellsFamily T j _) l, ?_⟩, ⟨pt (cellsFamily T j _) r, ?_⟩⟩
  · rw [← hg]; exact c₁
  · rw [← hg]; exact c₂

end NUple

/-- A bijective family of Γ-objects of two universes carries duals. -/
theorem hasDuals_of_families {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{a} n}
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{b} n} (U : ∀ m, UTrans (A.obj m) (A'.obj m))
    (hU : ∀ {m m' : SegalGamma} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (A'.map φ))
    (hb : ∀ m, (U m).IsBijective) (h : HasDuals A) : HasDuals A' :=
  ⟨admitsAdjoints_families (X := deloopingSpace A) (X' := deloopingSpace A')
      { app := fun k =>
          (U (SegalGamma.ofSimplex.obj (op (k.unop 0)))).app (op fun i => k.unop i.succ)
        natural := fun _ => UHom.Commutes.comp (hU _ _) ((U _).natural _) }
      (fun _ => hb _ _) h.1,
    fun j hj hjn => admitsAdjoints_families (U _) (hb _) (h.2 j hj hjn)⟩

end BraidedDualizability.FFTEngine
