import Canon.Lemmas.Links2.LocalSystem.CoveringSections
import Canon.Published2.LocalSystem.EtaleSection

/-!
# Tests for the sections of the étalé space
-/

namespace Published2.LocalSystem.EtaleSectionTests

universe u v w

open CategoryTheory TopologicalSpace Opposite TopCat TopCat.Presheaf

section Concrete

variable {X : TopCat.{v}} {C : Type u} [Category.{v} C] {CC : C → Type v} {FC : C → C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] [Limits.HasColimits.{v} C]
  [Limits.PreservesFilteredColimits (forget C)] {F : X.Presheaf C}

/-- The map `x ↦ s_x` is a section of the projection of the étalé space to `X`. -/
theorem base_etaleSection {U : Opens X} (s : ToType (F.obj (op U))) (x : U) :
    (etaleSection s x).base = x :=
  rfl

/-- Every point of the étalé space lies on the section given by some section of `F`. -/
theorem exists_etaleSection_eq (g : F.EtaleSpace) :
    ∃ (U : Opens X) (s : ToType (F.obj (op U))) (x : U), etaleSection s x = g := by
  obtain ⟨U, hU, s, hs⟩ := F.exists_germ_eq g.germ
  exact ⟨U, s, ⟨g.base, hU⟩, congrArg (EtaleSpace.mk g.base) hs⟩

/-- Two sections of `F` over `U` and `V` give the same point over `x` exactly when they agree near
`x`. -/
theorem etaleSection_eq_iff {U V : Opens X} (s : ToType (F.obj (op U))) (t : ToType (F.obj (op V)))
    (x : X) (hU : x ∈ U) (hV : x ∈ V) :
    etaleSection s ⟨x, hU⟩ = etaleSection t ⟨x, hV⟩ ↔
      ∃ (W : Opens X) (_ : x ∈ W) (i : W ⟶ U) (j : W ⟶ V), F.map i.op s = F.map j.op t := by
  constructor
  · intro h
    exact F.germ_eq x hU hV s t (by simpa [etaleSection] using h)
  · rintro ⟨W, hW, i, j, h⟩
    refine congrArg (EtaleSpace.mk x) ?_
    rw [← F.germ_res_apply i x hW s, h, F.germ_res_apply]

/-- The topology of the étalé space is the finest one for which the maps `x ↦ s_x` are
continuous. -/
theorem isOpen_iff {V : Set F.EtaleSpace} :
    IsOpen V ↔ ∀ (U : Opens X) (s : ToType (F.obj (op U))), IsOpen (etaleSection s ⁻¹' V) :=
  isOpen_etaleSpace_iff

end Concrete

/-- The sections of a sheaf of sets over `U` are the continuous sections of its étalé space. -/
theorem existsUnique_etaleSection_eq {X : TopCat.{v}} {F : X.Sheaf (Type v)} {U : Opens X}
    (σ : C(U, F.presheaf.EtaleSpace)) (hσ : ∀ x, (σ x).base = x) :
    ∃! s : F.presheaf.obj (op U), etaleSection s = σ := by
  have h (x : U) : ∃ (V : Opens X) (_ : x.1 ∈ V) (i : V ⟶ U) (s : F.presheaf.obj (op V)),
      ∀ y : V, σ (i y) = etaleSection s y := by
    obtain ⟨V, -, s, hs⟩ := EtaleSpace.exists_section_of_tendsto (σ.continuous.tendsto x)
    obtain ⟨_, hW, ⟨W, hWo, rfl⟩, hxW⟩ := eventually_nhds_iff.1 hs
    have hV : U ⊓ ⟨W, hWo⟩ ≤ V := fun y hy => by
      obtain ⟨h, -⟩ := hW ⟨y, hy.1⟩ hy.2
      rwa [hσ] at h
    refine ⟨U ⊓ ⟨W, hWo⟩, ⟨x.2, hxW⟩, homOfLE inf_le_left, F.presheaf.map (homOfLE hV).op s,
      fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨h, h'⟩ := hW ⟨y, hy.1⟩ hy.2
    have e := hσ ⟨y, hy.1⟩
    change σ ⟨y, hy.1⟩ = ⟨y, F.presheaf.germ _ y hy (F.presheaf.map (homOfLE hV).op s)⟩
    rw [F.presheaf.germ_res_apply]
    generalize σ ⟨y, hy.1⟩ = g at *
    obtain ⟨z, g⟩ := g
    obtain rfl : z = y := e
    exact congrArg (EtaleSpace.mk z) h'
  choose V hx i s hs using h
  have key : ∃! t : F.presheaf.obj (op U), ∀ x, F.presheaf.map (i x).op t = s x := by
    refine F.existsUnique_gluing' V U i (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx _⟩) s
      fun x y => TopCat.Presheaf.section_ext F _ _ _ fun z hz => ?_
    refine (F.presheaf.germ_res_apply ..).trans (Eq.trans ?_ (F.presheaf.germ_res_apply ..).symm)
    have := (hs x ⟨z, hz.1⟩).symm.trans (hs y ⟨z, hz.2⟩)
    simpa [etaleSection] using this
  have e (t : F.presheaf.obj (op U)) (x : U) (y : V x) : etaleSection t (i x y) =
      etaleSection (F.presheaf.map (i x).op t) y :=
    congrArg (EtaleSpace.mk (F := F.presheaf) y.1) (F.presheaf.germ_res_apply (i x) y.1 y.2 t).symm
  refine (existsUnique_congr fun t => ⟨fun h => ?_, fun h x => ?_⟩).1 key
  · ext1 x
    exact (e t x ⟨x, hx x⟩).trans ((congrArg (etaleSection · _) (h x)).trans (hs x ⟨x, hx x⟩).symm)
  · refine TopCat.Presheaf.section_ext F _ _ _ fun z hz => ?_
    have := (e t x ⟨z, hz⟩).symm.trans ((DFunLike.congr_fun h _).trans (hs x ⟨z, hz⟩))
    simpa [etaleSection] using this

/-- The germ at `x` of a continuous section `s` of a map `p : E → X` has the value `s x`. -/
theorem valueMap_etaleSection {X : TopCat.{v}} {E : Type v} [TopologicalSpace E] {p : E → X}
    {U : Opens X} (s : (sections p).presheaf.obj (op U)) (x : U) :
    valueMap p (etaleSection s x) = s.1 x :=
  stalkToFiber_germ _ _ _ _ _

end Published2.LocalSystem.EtaleSectionTests
