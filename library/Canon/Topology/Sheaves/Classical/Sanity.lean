import Canon.Topology.Sheaves.Classical
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

universe u v

open CategoryTheory Limits TopologicalSpace Opposite
open scoped Classical

namespace TopCat.Sheaf.Sanity

/-- `Bool` with the indiscrete topology. -/
def IBool : Type := Bool

instance : TopologicalSpace IBool := ⊤

instance : IndiscreteTopology IBool := ⟨rfl⟩

instance : Finite IBool := inferInstanceAs (Finite Bool)

/-- `ℕ` with the indiscrete topology. -/
def INat : Type := ℕ

instance : TopologicalSpace INat := ⊤

instance : IndiscreteTopology INat := ⟨rfl⟩

instance : Infinite INat := inferInstanceAs (Infinite ℕ)

/-- `Bool` with the indiscrete topology, as a space. -/
abbrev indiscreteBool : TopCat.{0} := TopCat.of IBool

/-- `ℕ` with the indiscrete topology, as a space. -/
abbrev indiscreteNat : TopCat.{0} := TopCat.of INat

/-- Three points; the open sets are `univ` and the sets not containing `2` (connected, but the
open set `{0, 1}` is discrete). -/
def Three : Type := Fin 3

instance : TopologicalSpace Three where
  IsOpen s := s = Set.univ ∨ (2 : Fin 3) ∉ s
  isOpen_univ := Or.inl rfl
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · simpa using ht
    · exact Or.inr fun h => hs h.1
  isOpen_sUnion S hS := by
    by_cases h : Set.univ ∈ S
    · exact Or.inl (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem h))
    · refine Or.inr fun ⟨s, hs, h2⟩ => ?_
      rcases hS s hs with rfl | h'
      · exact h hs
      · exact h' h2

/-- The abelian group `ℤ/2`. -/
abbrev zmodTwo : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

/-- `ℤ/2` is not a zero object. -/
lemma not_isZero_zmodTwo : ¬IsZero zmodTwo := fun h => by
  have := congrArg (fun f => f.hom (1 : ZMod 2)) (h.eq_of_src (𝟙 _) 0)
  simp at this

/-- Every element of a zero abelian group is `0`. -/
lemma eq_zero_of_isZero {A : AddCommGrpCat.{u}} (h : IsZero A) (a : A) : a = 0 := by
  simpa using congrArg (fun f => f.hom a) (h.eq_of_src (𝟙 A) 0)

/-- In a space with the indiscrete topology every point specialises to every point. -/
lemma specializes_of_indiscrete {α : Type} [TopologicalSpace α] [IndiscreteTopology α]
    (x y : α) : x ⤳ y :=
  specializes_iff_forall_open.2 fun s hs hy => by
    rw [IndiscreteTopology.eq_top α] at hs
    rcases (TopologicalSpace.isOpen_top_iff s).1 hs with rfl | rfl
    · simp at hy
    · trivial

/-- A continuous map from a space in which every open set is `∅` or `univ` (here: the
top open of an indiscrete space, or of `Three`) to a discrete space is constant. -/
lemma const_of_open_univ {α Γ : Type} [TopologicalSpace α] [TopologicalSpace Γ]
    [DiscreteTopology Γ] (f : C(α, Γ)) (a b : α)
    (h : ∀ s : Set α, IsOpen s → a ∈ s → b ∈ s) : f a = f b :=
  (h _ ((isOpen_discrete {f a}).preimage f.continuous) rfl).symm

/-- A point to which `p` specialises lies in the support of a skyscraper presheaf at `p`
with value `ℤ/2`. -/
lemma mem_stalkSupport_skyscraper {X : TopCat.{0}} (p : X) {y : X} (h : p ⤳ y) :
    y ∈ (skyscraperPresheaf p zmodTwo).stalkSupport := fun hz =>
  not_isZero_zmodTwo (hz.of_iso (skyscraperPresheafStalkOfSpecializes p zmodTwo h).symm)

/-- A point to which `p` does not specialise is outside the support of a skyscraper
presheaf at `p`. -/
lemma not_mem_stalkSupport_skyscraper {X : TopCat.{0}} (p : X) {y : X} (h : ¬p ⤳ y) :
    y ∉ (skyscraperPresheaf p zmodTwo).stalkSupport := fun hy =>
  hy (skyscraperPresheafStalkOfNotSpecializesIsTerminal p zmodTwo h).isZero

/-- Restriction from `U` to itself is the identity. Catches a presheaf notion without the functor
identity law. Catalogue: nt-def-presheaf. -/
theorem presheaf_map_id {X : TopCat.{u}} (F : Presheaf AddCommGrpCat.{u} X) (U : Opens X) :
    F.map (𝟙 (op U)) = 𝟙 (F.obj (op U)) :=
  F.map_id _

/-- Degenerate case decided by the conventions: a presheaf need not vanish on `∅` (the constant
presheaf `ℤ` on a point). Catches a presheaf notion that silently imposes `F(∅) = 0`.
Catalogue: nt-def-presheaf. -/
theorem presheaf_bot_need_not_vanish :
    ∃ F : Presheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1}), ¬IsZero (F.obj (op ⊥)) :=
  ⟨(Functor.const _).obj (AddCommGrpCat.of ℤ), fun h => by
    have : Subsingleton ℤ := AddCommGrpCat.isZero_of_iff_subsingleton.mp h
    exact absurd (Subsingleton.elim (0 : ℤ) 1) (by decide)⟩

/-- Every sheaf of abelian groups has zero group of sections over the empty open set.
Catches a sheaf notion that omits the empty covering. Catalogue: nt-def-sheaf. -/
theorem isZero_sections_bot {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    IsZero (F.presheaf.obj (op ⊥)) :=
  F.isTerminalOfEmpty.isZero

/-- Non-instance: the constant presheaf `ℤ` on a point is not a sheaf. Catches a sheaf condition
checked only on nonempty coverings. Catalogue: nt-def-sheaf. -/
theorem constPresheaf_not_isSheaf :
    ¬Presheaf.IsSheaf
      ((Functor.const (Opens (TopCat.of PUnit.{1}))ᵒᵖ).obj (AddCommGrpCat.of ℤ)) := fun h => by
  have : Subsingleton ℤ :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mp (isZero_sections_bot ⟨_, h⟩)
  exact absurd (Subsingleton.elim (0 : ℤ) 1) (by decide)

/-- Characterisation: the sheaf condition is unique gluing of compatible families. Catalogue:
nt-def-sheaf. -/
theorem isSheaf_iff_uniqueGluing {X : TopCat.{u}} (F : Presheaf AddCommGrpCat.{u} X) :
    F.IsSheaf ↔ F.IsSheafUniqueGluing :=
  Presheaf.isSheaf_iff_isSheafUniqueGluing F

/-- On the indiscrete (connected) space `Bool` every global section of the constant sheaf is
constant. Catches a constant sheaf whose sections are all maps `U → Γ` (e.g. `Γ` indiscrete).
Catalogue: nt-con-constant-sheaf. -/
theorem constantSheafOfDiscrete_section_const (Γ : Type) [AddCommGroup Γ]
    (s : (constantSheafOfDiscrete indiscreteBool Γ).presheaf.obj (op ⊤))
    (a b : (⊤ : Opens indiscreteBool)) :
    letI : TopologicalSpace Γ := ⊥
    (show C((⊤ : Opens indiscreteBool), Γ) from s) a = (show C(_, Γ) from s) b := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  refine const_of_open_univ _ a b fun t ht ha => ?_
  obtain ⟨t', ht', rfl⟩ := isOpen_induced_iff.1 ht
  rcases (TopologicalSpace.isOpen_top_iff t').1 ht' with rfl | rfl
  · exact ha.elim
  · trivial

/-- On the discrete two-point space the constant sheaf `ℤ/2` has a global section taking
different values at the two points. Catches the constant presheaf `U ↦ Γ` (sections constant).
Catalogue: nt-con-constant-sheaf. -/
theorem constantSheafOfDiscrete_section_nonconst :
    ∃ s : (constantSheafOfDiscrete (TopCat.of Bool) (ZMod 2)).presheaf.obj (op ⊤),
      letI : TopologicalSpace (ZMod 2) := ⊥
      (show C((⊤ : Opens (TopCat.of Bool)), ZMod 2) from s) ⟨true, _root_.trivial⟩ ≠
        (show C(_, ZMod 2) from s) ⟨false, _root_.trivial⟩ := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  refine ⟨(⟨fun x => if x.1 then 1 else 0, continuous_of_discreteTopology⟩ :
    C((⊤ : Opens (TopCat.of Bool)), ZMod 2)), ?_⟩
  show (1 : ZMod 2) ≠ 0
  decide

/-- Restriction of the constant sheaf is restriction of functions. Catalogue:
nt-con-constant-sheaf. -/
theorem constantSheafOfDiscrete_map_apply {X : TopCat.{0}} {U V : Opens X} (h : V ≤ U)
    (f : C(U, ℤ)) (y : V) :
    letI : TopologicalSpace ℤ := ⊥
    (show C(V, ℤ) from (constantSheafOfDiscrete X ℤ).presheaf.map (homOfLE h).op
      (show (constantSheafOfDiscrete X ℤ).presheaf.obj (op U) from f)) y = f ⟨y.1, h y.2⟩ :=
  rfl

/-- Every element of the stalk is the germ of a section. Catalogue: nt-def-stalk-of-a-sheaf-2. -/
theorem stalk_exists_germ {X : TopCat.{u}} (F : Presheaf AddCommGrpCat.{u} X) (x : X)
    (t : F.stalk x) : ∃ (U : Opens X) (m : x ∈ U) (s : F.obj (op U)), F.germ U x m s = t :=
  F.exists_germ_eq t

/-- Sections with the same germ at `x` agree on a smaller neighbourhood of `x`. Catches a stalk
that is the sections over a fixed neighbourhood. Catalogue: nt-def-stalk-of-a-sheaf-2. -/
theorem stalk_germ_eq {X : TopCat.{u}} (F : Presheaf AddCommGrpCat.{u} X) {U V : Opens X}
    (x : X) (hU : x ∈ U) (hV : x ∈ V) (s : F.obj (op U)) (t : F.obj (op V))
    (h : F.germ U x hU s = F.germ V x hV t) :
    ∃ (W : Opens X) (_ : x ∈ W) (iU : W ⟶ U) (iV : W ⟶ V), F.map iU.op s = F.map iV.op t :=
  F.germ_eq x hU hV s t h

/-- Every stalk of a locally ringed space is a local ring. Catalogue:
nt-def-locally-ringed-space. -/
theorem lrs_stalk_isLocalRing (X : AlgebraicGeometry.LocallyRingedSpace.{u}) (x : X) :
    IsLocalRing (X.presheaf.stalk x) :=
  X.isLocalRing x

/-- Morphisms of locally ringed spaces are local on stalks. Catches morphisms of ringed spaces
without the locality condition. Catalogue: nt-def-locally-ringed-space. -/
theorem lrs_hom_isLocalHom {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}} (f : X ⟶ Y)
    (x : X) : IsLocalHom (f.stalkMap x).hom :=
  inferInstance

/-- The projection `E(P) → X` is continuous. Catalogue: nt-con-espace-tal. -/
theorem etale_base_continuous {X : TopCat.{u}} (P : Presheaf (Type u) X) :
    Continuous (Presheaf.EtaleSpace.base (F := P)) :=
  Presheaf.EtaleSpace.continuous_base P

/-- The set of germs `{s_x | x ∈ U}` of a section is open in `E(P)`. Catches a discrete or
pulled-back topology on `E(P)`. Catalogue: nt-con-espace-tal. -/
theorem etale_sectionImage_isOpen {X : TopCat.{u}} (P : Presheaf (Type u) X) (U : Opens X)
    (s : P.obj (op U)) :
    IsOpen {g : P.EtaleSpace | ∃ h, g.germ = P.germ U g.base h s} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, s, rfl⟩

/-- For the skyscraper presheaf at `true` on the discrete space `Bool`, every section of `P♭` over
the whole space vanishes at `false`, where the stalk is zero. Catches a `P♭` built from sections
instead of stalks. Catalogue: nt-con-the-sheaf-p-built-from-the-stalks-of-a-presheaf. -/
theorem stalkProductSheaf_skyscraper_false
    (s : (Presheaf.stalkProductSheaf (skyscraperPresheaf (X := TopCat.of Bool) true
      zmodTwo)).presheaf.obj (op ⊤)) :
    s ⟨false, _root_.trivial⟩ = 0 :=
  eq_zero_of_isZero (skyscraperPresheafStalkOfNotSpecializesIsTerminal _ zmodTwo
    fun h => Bool.false_ne_true h.eq.symm).isZero _

/-- For a sheaf `F`, the natural map `F(U) → F♭(U)`, `s ↦ (s_x)_{x ∈ U}`, is injective (Milne's
condition (a)). Catches a natural map that forgets the section. Catalogue:
nt-con-the-sheaf-p-built-from-the-stalks-of-a-presheaf. -/
theorem stalkProductSheaf_germs_injective {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) :
    Function.Injective ((Presheaf.toStalkProductSheaf F.presheaf).app (op U)) :=
  fun s t h => TopCat.Presheaf.section_ext F U s t fun x hx => congrFun h ⟨x, hx⟩

/-- `P♭` is flabby (families of germs extend by zero). Catches a `P♭` with a compatibility
condition on the families. Catalogue: nt-con-the-sheaf-p-built-from-the-stalks-of-a-presheaf. -/
theorem stalkProductSheaf_isFlasque {X : TopCat.{u}} (P : Presheaf AddCommGrpCat.{u} X) :
    (Presheaf.stalkProductSheaf P).IsFlasque := by
  refine ⟨fun {U V} i => (AddCommGrpCat.epi_iff_surjective _).2 fun f => ?_⟩
  refine ⟨show (x : U.unop) → P.stalk x from
    fun x => if h : x.1 ∈ V.unop then f ⟨x.1, h⟩ else 0, ?_⟩
  funext y
  exact dif_pos y.2

/-- The skyscraper sheaf `Λ_p` has stalk `Λ` at `p`. Catalogue:
nt-con-skyscraper-sheaf-topological. -/
theorem skyscraperSheaf_stalk_self {X : TopCat.{u}} (p : X) (Λ : AddCommGrpCat.{u}) :
    Nonempty ((skyscraperSheaf p Λ).presheaf.stalk p ≅ Λ) :=
  ⟨skyscraperPresheafStalkOfSpecializes p Λ specializes_rfl⟩

/-- On a T₁ space the skyscraper sheaf `Λ_p` has zero stalk at every `y ≠ p`. Catalogue:
nt-con-skyscraper-sheaf-topological. -/
theorem skyscraperSheaf_stalk_isZero_of_ne {X : TopCat.{u}} [T1Space X] (p y : X) (hy : y ≠ p)
    (Λ : AddCommGrpCat.{u}) : IsZero ((skyscraperSheaf p Λ).presheaf.stalk y) :=
  (skyscraperPresheafStalkOfNotSpecializesIsTerminal p Λ fun h => hy h.eq.symm).isZero

/-- Characterisation: `Hom(F, Λ_p) ≃ Hom(F_p, Λ)`. Catalogue:
nt-con-skyscraper-sheaf-topological. -/
theorem skyscraperSheaf_homEquiv {X : TopCat.{u}} (p : X) (Λ : AddCommGrpCat.{u})
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    Nonempty ((F.presheaf.stalk p ⟶ Λ) ≃ (F ⟶ skyscraperSheaf p Λ)) :=
  ⟨(stalkSkyscraperSheafAdjunction p).homEquiv F Λ⟩

/-- On the discrete space `Bool`, the skyscraper presheaf at `true` with value `ℤ/2` has support
`{true}`. Catches the complement (points with zero stalk). Catalogue: nt-def-support-of-a-sheaf. -/
theorem stalkSupport_skyscraper_discrete :
    (skyscraperPresheaf (X := TopCat.of Bool) true zmodTwo).stalkSupport = {true} := by
  ext y
  cases y
  · simpa using not_mem_stalkSupport_skyscraper (X := TopCat.of Bool) true
      fun h => Bool.false_ne_true h.eq.symm
  · simpa using mem_stalkSupport_skyscraper (X := TopCat.of Bool) true specializes_rfl

/-- On the indiscrete space `ℕ`, the skyscraper presheaf at `0` with value `ℤ/2` has every point
in its support. Catches a support read off the construction (`{p}`) instead of the stalks.
Catalogue: nt-def-support-of-a-sheaf. -/
theorem stalkSupport_skyscraper_indiscrete :
    (skyscraperPresheaf (X := indiscreteNat) ((0 : ℕ) : INat) zmodTwo).stalkSupport = Set.univ :=
  Set.eq_univ_of_forall fun y => mem_stalkSupport_skyscraper _ (specializes_of_indiscrete _ y)

/-- Degenerate: the skyscraper sheaf with value `0` has empty support. Catalogue:
nt-def-support-of-a-sheaf. -/
theorem stalkSupport_skyscraper_zero {X : TopCat.{u}} (p : X) :
    (skyscraperSheaf p (AddCommGrpCat.of PUnit.{u + 1})).presheaf.stalkSupport = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y hy => hy ?_
  by_cases h : p ⤳ y
  · exact (AddCommGrpCat.isZero_of_subsingleton _).of_iso
      (skyscraperPresheafStalkOfSpecializes p _ h)
  · exact (skyscraperPresheafStalkOfNotSpecializesIsTerminal p _ h).isZero

/-- The closed support of a sheaf of abelian groups is the closure of the set of points with
nonzero stalk. Catches a closed support without the complement or with the wrong vanishing
condition. Catalogue: nt-def-support-of-a-sheaf. -/
theorem closedSupport_eq_closure {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    F.closedSupport = closure F.presheaf.stalkSupport := by
  rw [TopCat.Sheaf.closedSupport, closure_eq_compl_interior_compl]
  congr 1
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun U hU => interior_maximal (fun x hx => ?_) U.isOpen
    simpa [TopCat.Presheaf.stalkSupport] using hU x hx
  · intro x hx
    refine Set.mem_iUnion₂.2
      ⟨⟨interior F.presheaf.stalkSupportᶜ, isOpen_interior⟩, fun y hy => ?_, hx⟩
    simpa [TopCat.Presheaf.stalkSupport] using interior_subset hy

/-- The closed support of a sheaf of abelian groups is closed. Catalogue:
nt-def-support-of-a-sheaf. -/
theorem isClosed_closedSupport {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    IsClosed F.closedSupport := by
  rw [closedSupport_eq_closure]
  exact isClosed_closure

/-- On the discrete space `Bool`, the skyscraper sheaf at `true` with value `ℤ/2` has closed
support `{true}`. Catalogue: nt-def-support-of-a-sheaf. -/
theorem closedSupport_skyscraper_discrete :
    (skyscraperSheaf (X := TopCat.of Bool) true zmodTwo).closedSupport = {true} := by
  rw [closedSupport_eq_closure, closure_discrete]
  exact stalkSupport_skyscraper_discrete

/-- On a T₁ space the skyscraper sheaf at a point is a skyscraper sheaf. Catalogue:
nt-def-skyscraper-sheaf. -/
theorem isSkyscraper_skyscraperSheaf {X : TopCat.{0}} [T1Space X] (p : X) :
    (skyscraperSheaf p zmodTwo).IsSkyscraper :=
  (Set.finite_singleton p).subset fun y hy => by
    by_contra hne
    exact not_mem_stalkSupport_skyscraper p (fun h => hne h.eq.symm) hy

/-- On the indiscrete space `Bool` the skyscraper sheaf at `true` has nonzero stalks at both
points and is a skyscraper sheaf: the support is finite, not a single point. Catches "at most one
point". Catalogue: nt-def-skyscraper-sheaf. -/
theorem isSkyscraper_indiscreteBool :
    (skyscraperSheaf (X := indiscreteBool) (true : IBool) zmodTwo).IsSkyscraper ∧
      (skyscraperPresheaf (X := indiscreteBool) (true : IBool) zmodTwo).stalkSupport =
        Set.univ :=
  ⟨Set.toFinite _, Set.eq_univ_of_forall fun y =>
    mem_stalkSupport_skyscraper _ (specializes_of_indiscrete _ y)⟩

/-- Non-instance: on the indiscrete space `ℕ` the skyscraper sheaf at `0` has infinite (countable)
support, so it is not a skyscraper sheaf. Catches definitions that allow countable support, or
that otherwise fail to require the support to be a single point.
Catalogue: nt-def-skyscraper-sheaf. -/
theorem not_isSkyscraper_indiscreteNat :
    ¬(skyscraperSheaf (X := indiscreteNat) ((0 : ℕ) : INat) zmodTwo).IsSkyscraper := fun h =>
  Set.infinite_univ (α := INat) (by rw [← stalkSupport_skyscraper_indiscrete]; exact h)

/-- Degenerate case decided by the conventions: the zero sheaf (skyscraper with value `0`, here on
the indiscrete space `ℕ`) is a skyscraper sheaf. Catches a definition requiring nonempty support.
Catalogue: nt-def-skyscraper-sheaf. -/
theorem isSkyscraper_zero :
    (skyscraperSheaf (X := indiscreteNat) ((0 : ℕ) : INat)
      (AddCommGrpCat.of PUnit.{1})).IsSkyscraper := by
  unfold TopCat.Sheaf.IsSkyscraper
  exact Set.finite_empty.subset (stalkSupport_skyscraper_zero (X := indiscreteNat) _).subset

/-- Characterisation: flasque iff every restriction map is surjective. Catalogue:
nt-def-flasque-flabby-sheaf. -/
theorem isFlasque_iff_surjective {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    F.IsFlasque ↔ ∀ {U V : (Opens X)ᵒᵖ} (i : U ⟶ V), Function.Surjective (F.presheaf.map i) :=
  ⟨fun h _ _ i => (AddCommGrpCat.epi_iff_surjective _).1 (h.epi i),
    fun h => ⟨fun i => (AddCommGrpCat.epi_iff_surjective _).2 (h i)⟩⟩

/-- The skyscraper sheaf `Λ_p` is flasque. Catalogue: nt-def-flasque-flabby-sheaf. -/
theorem skyscraperSheaf_isFlasque {X : TopCat.{u}} (p : X) (Λ : AddCommGrpCat.{u}) :
    (skyscraperSheaf p Λ).IsFlasque :=
  isFlasque_skyscraperSheaf_of_hasZeroObject p Λ

/-- Non-instance: on the connected space `Three` the constant sheaf `ℤ` is not flasque: the section
`x ↦ x` over the disconnected open `{0, 1}` does not extend. Catches definitions that put the
wrong condition on the restriction maps (e.g. injectivity instead of surjectivity).
Catalogue: nt-def-flasque-flabby-sheaf. -/
theorem constantSheaf_three_not_isFlasque :
    ¬(constantSheafOfDiscrete (TopCat.of Three) ℤ).IsFlasque := fun hfl => by
  let _ : TopologicalSpace ℤ := ⊥
  let U : Opens (TopCat.of Three) := ⟨{x | x ≠ (2 : Fin 3)}, Or.inr fun h => h rfl⟩
  let g : C(U, ℤ) := ⟨fun x => ((show Fin 3 from x.1).val : ℤ), by
    refine continuous_def.2 fun s _ => isOpen_induced_iff.2 ⟨Subtype.val '' (_ ⁻¹' s),
      Or.inr ?_, Set.preimage_image_eq _ Subtype.val_injective⟩
    rintro ⟨x, _, hx⟩
    exact x.2 hx⟩
  obtain ⟨f, hf⟩ := (isFlasque_iff_surjective _).1 hfl (homOfLE (le_top : U ≤ ⊤)).op g
  let f' : C((⊤ : Opens (TopCat.of Three)), ℤ) := f
  have hc : ∀ a, f' ⟨(2 : Fin 3), _root_.trivial⟩ = f' a := fun a =>
    const_of_open_univ f' _ a fun t ht h2 => by
      obtain ⟨t', ht' | ht', rfl⟩ := isOpen_induced_iff.1 ht
      · exact ht' ▸ _root_.trivial
      · exact (ht' h2).elim
  have h0 : f' ⟨(0 : Fin 3), _root_.trivial⟩ = 0 :=
    congrArg (fun k => (show C(U, ℤ) from k) ⟨(0 : Fin 3), (by decide : (0 : Fin 3) ≠ 2)⟩) hf
  have h1 : f' ⟨(1 : Fin 3), _root_.trivial⟩ = 1 :=
    congrArg (fun k => (show C(U, ℤ) from k) ⟨(1 : Fin 3), (by decide : (1 : Fin 3) ≠ 2)⟩) hf
  have h := (hc ⟨(0 : Fin 3), _root_.trivial⟩).symm.trans (hc ⟨(1 : Fin 3), _root_.trivial⟩)
  rw [h0, h1] at h
  exact absurd h (by decide)

/-- In an abelian category `0 → A → A ⊕ B → B → 0` (inclusion, projection) is short
exact. Catalogue: nt-def-short-exact-sequence. -/
theorem shortExact_biprod {C : Type u} [Category.{v} C] [Abelian C] (A B : C) :
    (ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd biprod.inl_snd).ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact

/-- The cokernel of `A → A ⊕ B` is `B`. Catalogue: nt-def-short-exact-sequence. -/
theorem cokernel_biprod_inl {C : Type u} [Category.{v} C] [Abelian C] (A B : C) :
    Nonempty (cokernel (biprod.inl : A ⟶ A ⊞ B) ≅ B) :=
  ⟨(colimit.isColimit _).coconePointUniqueUpToIso (shortExact_biprod A B).gIsCokernel⟩

/-- Non-instance: `0 → 0 → ℤ → 0 → 0` is not short exact (mono and epi, but not exact). Catches a
short exactness that drops exactness in the middle. Catalogue: nt-def-short-exact-sequence. -/
theorem zero_int_zero_not_shortExact :
    ¬(ShortComplex.mk (0 : AddCommGrpCat.of PUnit.{1} ⟶ AddCommGrpCat.of ℤ)
      (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of PUnit.{1}) (by simp)).ShortExact := fun h => by
  obtain ⟨x₁, hx⟩ := (ShortComplex.ab_exact_iff _).mp h.exact (1 : ℤ) (Subsingleton.elim _ _)
  exact absurd hx (by simp)

end TopCat.Sheaf.Sanity
