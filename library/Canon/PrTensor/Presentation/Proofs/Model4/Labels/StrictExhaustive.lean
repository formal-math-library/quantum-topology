import Canon.PrTensor.Presentation.Proofs.Model4.Labels.HomEnds
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StringCells

/-!
# Functors and transformations exhaust the morphisms of strings of grids

Read in nerves of groupoids of chains, every 3-morphism between two bimodule categories in the
space of strings of grids is joined to a functor, and the space of 4-morphisms between two
functors is discrete, its points being the transformations.

See more: Johnson-Freyd and Scheimbauer, arXiv:1502.06526, Section 8.

## Main results

* `CellLabels4.surjective_π₀_stringThree`: functors reach every component of 3-morphisms;
* `CellLabels4.bijective_π₀_stringFour`: transformations are the components of 4-morphisms;
* `CellLabels4.isWeakEquivalence_stringFour_component`: these components are contractible.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor GridDiagram Universe Universe.GroupoidNerve

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}}

namespace CellLabels4

variable {L : CellLabels4 S G} {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D}

/-- A 3-morphism between two bimodule categories is a string between them on their sides. -/
theorem faces_stringThreeHom (v : (Hom (L.stringTwo M) (L.stringTwo N)).Object) (i : Fin 2) :
    (G.restrS 1 1 1 (SimplexCategory.δ i)).obj (chainObj (A := G.cat 1 1 1 1) v.1.1.1) =
        L.two (![N, M] i) ∧
      (G.restrQ 1 1 (SimplexCategory.δ i) 1).obj (chainObj (A := G.cat 1 1 1 1) v.1.1.1) =
          (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (L.one (![D, C] i)) ∧
      (G.restrP 1 (SimplexCategory.δ i) 1 1).obj (chainObj (A := G.cat 1 1 1 1) v.1.1.1) =
        (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
          ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj (![B, A] i))) := by
  let w := v.1.1.1
  have keyS : ∀ {i : Fin 2} {z : S.Two C D},
      (coreNerve.{u + 1}.map (X := (G.cat 1 1 1 1, op ⦋0⦌)) (Y := (G.cat 1 1 1 0, op ⦋0⦌))
        ((G.restrS 1 1 1 (SimplexCategory.δ i)).toCatHom, 𝟙 _)).app (op ⦋0⦌) w =
          (objectSimplex (L.stringTwo z) (MultiSimplex.zero 1)).1.1 →
      (G.restrS 1 1 1 (SimplexCategory.δ i)).obj (chainObj (A := G.cat 1 1 1 1) w) = L.two z := by
    intro i z h
    refine ((chainObj_map _ _ w).symm.trans (congrArg (chainObj (A := G.cat 1 1 1 0)) h)).trans ?_
    refine (chainObj_map (A := G.cat 1 1 1 0) (B := G.cat 1 1 1 0) _ _ _).trans ?_
    exact (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).trans
      (congrArg (chainObj (A := G.cat 1 1 1 0)) (L.stringTwo_val z))
  have keyQ : ∀ {i : Fin 2} {z : S.One A B},
      (coreNerve.{u + 1}.map (X := (G.cat 1 1 1 1, op ⦋0⦌)) (Y := (G.cat 1 1 0 1, op ⦋0⦌))
        ((G.restrQ 1 1 (SimplexCategory.δ i) 1).toCatHom, 𝟙 _)).app (op ⦋0⦌) w =
          (objectSimplex (L.stringOne z)
            ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))).1 →
      (G.restrQ 1 1 (SimplexCategory.δ i) 1).obj (chainObj (A := G.cat 1 1 1 1) w) =
        (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (L.one z) := by
    intro i z h
    refine ((chainObj_map _ _ w).symm.trans (congrArg (chainObj (A := G.cat 1 1 0 1)) h)).trans ?_
    refine (chainObj_map (A := G.cat 1 1 0 0) (B := G.cat 1 1 0 1) _ _ _).trans ?_
    exact (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _).trans
      (congrArg (fun t ↦ (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj
        (chainObj (A := G.cat 1 1 0 0) t)) (L.stringOne_val z))
  have keyP : ∀ {i : Fin 2} {z : S.Obj},
      (coreNerve.{u + 1}.map (X := (G.cat 1 1 1 1, op ⦋0⦌)) (Y := (G.cat 1 0 1 1, op ⦋0⦌))
        ((G.restrP 1 (SimplexCategory.δ i) 1 1).toCatHom, 𝟙 _)).app (op ⦋0⦌) w =
          objectSimplex (L.stringObj z) ((MultiSimplex.cons 2).obj
            (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))) →
      (G.restrP 1 (SimplexCategory.δ i) 1 1).obj (chainObj (A := G.cat 1 1 1 1) w) =
        (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
          ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj z)) := by
    intro i z h
    refine ((chainObj_map _ _ w).symm.trans (congrArg (chainObj (A := G.cat 1 0 1 1)) h)).trans ?_
    refine (chainObj_map (A := G.cat 1 0 0 0) (B := G.cat 1 0 1 1) _ _ _).trans ?_
    refine Eq.trans ?_ (restr_restr_obj (G := G) (𝟙 _) rfl rfl rfl _).symm
    exact (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) _).trans (congrArg (fun t ↦ (G.restr (𝟙 _) _ _ _).obj
        (chainObj (A := G.cat 1 0 0 0) t)) (L.stringObj_eq z))
  have hS := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.2
  have hQ := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.1.2
  have hP := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.1.1.2
  fin_cases i
  · exact ⟨keyS (congrArg (fun t ↦ t.1.1) hS.2), keyQ (congrArg Subtype.val hQ.2), keyP hP.2⟩
  · exact ⟨keyS (congrArg (fun t ↦ t.1.1) hS.1), keyQ (congrArg Subtype.val hQ.1), keyP hP.1⟩

/-- A functor reaches every component of the space of 3-morphisms between two bimodule
categories. -/
theorem surjective_π₀_stringThree (hL : L.IsExhaustive) (M N : S.Two C D) :
    Function.Surjective fun F : S.Three M N ↦ SSet.π₀.mk (L.stringThree F) := by
  intro c
  obtain ⟨v, rfl⟩ := c.mk_surjective
  let f : G.cat 1 1 1 1 := chainObj v.1.1.1
  obtain ⟨F, e, he⟩ := hL.exists_three f (faces_stringThreeHom v 1).1 (faces_stringThreeHom v 0).1
    (faces_stringThreeHom v 1).2.1 (faces_stringThreeHom v 0).2.1
    (faces_stringThreeHom v 1).2.2 (faces_stringThreeHom v 0).2.2
  refine ⟨F, ?_⟩
  let K := ((G.stringChart.hom (L.stringObj A) (L.stringObj B)).hom (L.stringOne C)
    (L.stringOne D)).hom (L.stringTwo M) (L.stringTwo N)
  let u : (⟨ComposableArrows.mk₀ f⟩ : Core (ComposableArrows (G.cat 1 1 1 1) 0)) ⟶
      ⟨ComposableArrows.mk₀ (L.three F)⟩ :=
    (Core.isoMk (ComposableArrows.isoMk₀ e)).hom
  have hu : K.Fixed (MultiSimplex.zero 1) u := by
    refine ⟨⟨⟨trivial, fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩,
      fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩,
      fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩ <;>
      obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
    exacts [he.1 i, he.2.1 i, he.2.2 i]
  obtain ⟨α, hα⟩ := K.exists_edge (MultiSimplex.zero 1) v (ComposableArrows.mk₁ u)
    (Or.inl (congrArg Core.mk (ComposableArrows.ext₀ rfl))) hu
  refine (SSet.π₀.sound (SSet.Edge.mk α (K.injective _ _ ?_) (K.injective _ _ ?_))).symm <;>
    refine (NatTrans.naturality_apply (K.incl (MultiSimplex.zero 1)) _ α).trans ?_ <;>
    rw [hα]
  · exact ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))
  · exact Eq.trans (b := objChain (A := G.cat 1 1 1 1) (L.three F))
      (ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl)))
      (L.stringThree_val F).symm

variable {F F' : S.Three M N}

/-- The arrow of a chain of length one determines it. -/
theorem arrowChain_injective {A : Cat.{u + 1, u + 1}} {x y : A} {f g : x ⟶ y}
    (h : arrowChain f = arrowChain g) : f = g := by
  have h' : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g :=
    congrArg (fun t : ComposableArrows (Core (ComposableArrows A 1)) 0 ↦ (t.obj 0).of) h
  exact (Functor.congr_hom h' (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

-- Four nested spaces of morphisms make the unifications long.
set_option maxHeartbeats 1000000 in
/-- A 4-morphism between two functors is the chain of a morphism fixing the ends. -/
theorem exists_fixesEnds_stringFourHom
    (v : (Hom (L.stringThree F) (L.stringThree F')).Object) :
    ∃ w : L.three F ⟶ L.three F', FixesEnds w ∧ v.1.1.1.1 = arrowChain w := by
  let E : Cat.{u + 1, u + 1} := G.cat 1 1 1 1
  let t : ComposableArrows E 1 :=
    ((v.1.1.1.1 : ComposableArrows (Core (ComposableArrows E 1)) 0).obj 0).of
  have hv := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.2
  have key : ∀ {i : Fin 2} {z : S.Three M N},
      (coreNerve.{u + 1}.map (X := (E, op ⦋1⦌)) (Y := (E, op ⦋0⦌))
        ((G.restr (𝟙 _) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).toCatHom, (SimplexCategory.δ i).op)).app
          (op ⦋0⦌) v.1.1.1.1 = (objectSimplex (L.stringThree z) (MultiSimplex.zero 0)).1.1.1 →
      t.obj ((SimplexCategory.δ i).toOrderHom 0) = L.three z := by
    intro i z h
    refine ((Functor.congr_obj restr_id _).symm.trans (congrArg (chainObj (A := E)) h)).trans ?_
    refine (chainObj_map (A := E) (B := E) _ _ _).trans ?_
    exact (restr_self_obj rfl rfl rfl _).trans
      (congrArg (chainObj (A := E)) (L.stringThree_val z))
  have h₀ : t.obj 0 = L.three F := key (i := 1) (congrArg (fun w ↦ w.1.1.1) hv.1)
  have h₁ : t.obj 1 = L.three F' := key (i := 0) (congrArg (fun w ↦ w.1.1.1) hv.2)
  have deg : ∀ {B : Cat.{u + 1, u + 1}} {z : B} {σ : ComposableArrows B 1},
      σ = ComposableArrows.mk₁ (𝟙 z) → IsEqToHom (edgeHom σ) := by
    rintro B z σ rfl
    exact ⟨rfl, rfl⟩
  let u : L.three F ⟶ L.three F' := eqToHom h₀.symm ≫ edgeHom t ≫ eqToHom h₁
  have fix : ∀ {B : Cat.{u + 1, u + 1}} (R : E ⥤ B), IsEqToHom (R.map (edgeHom t)) →
      IsEqToHom (R.map u) := fun R h ↦ by
    simp only [u, Functor.map_comp]
    exact ((isEqToHom_eqToHom _).map R).comp (h.comp ((isEqToHom_eqToHom _).map R))
  have hS := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.1.2
  have hQ := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.1.1.2
  have hP := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.1.1.1.2
  have keyS : ∀ {i : Fin 2} {z : S.Two C D},
      (coreNerve.{u + 1}.map (X := (E, op ⦋1⦌)) (Y := (G.cat 1 1 1 0, op ⦋1⦌))
        ((G.restrS 1 1 1 (SimplexCategory.δ i)).toCatHom, 𝟙 _)).app (op ⦋0⦌) v.1.1.1.1 =
          (objectSimplex (L.stringTwo z)
            ((MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))).1.1 →
      IsEqToHom ((G.restrS 1 1 1 (SimplexCategory.δ i)).map u) := by
    intro i z h
    refine fix _ ?_
    have h' := congrArg (fun w : ComposableArrows (Core (ComposableArrows (G.cat 1 1 1 0) 1)) 0 ↦
      (w.obj 0).of) (h.trans ((congrArg _ (L.stringTwo_val z)).trans
        (coreNerve_map_objChain_degenerate _ _ _)))
    exact deg (B := G.cat 1 1 1 0) h'
  have keyQ : ∀ {i : Fin 2} {z : S.One A B},
      (coreNerve.{u + 1}.map (X := (E, op ⦋1⦌)) (Y := (G.cat 1 1 0 1, op ⦋1⦌))
        ((G.restrQ 1 1 (SimplexCategory.δ i) 1).toCatHom, 𝟙 _)).app (op ⦋0⦌) v.1.1.1.1 =
          (objectSimplex (L.stringOne z) ((MultiSimplex.cons 1).obj
            (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)))).1 →
      IsEqToHom ((G.restrQ 1 1 (SimplexCategory.δ i) 1).map u) := by
    intro i z h
    refine fix _ ?_
    have h' := congrArg (fun w : ComposableArrows (Core (ComposableArrows (G.cat 1 1 0 1) 1)) 0 ↦
      (w.obj 0).of) (h.trans ((congrArg _ (L.stringOne_val z)).trans
        (coreNerve_map_objChain_degenerate _ _ _)))
    exact deg (B := G.cat 1 1 0 1) h'
  have keyP : ∀ {i : Fin 2} {z : S.Obj},
      (coreNerve.{u + 1}.map (X := (E, op ⦋1⦌)) (Y := (G.cat 1 0 1 1, op ⦋1⦌))
        ((G.restrP 1 (SimplexCategory.δ i) 1 1).toCatHom, 𝟙 _)).app (op ⦋0⦌) v.1.1.1.1 =
          objectSimplex (L.stringObj z) ((MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj
            (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)))) →
      IsEqToHom ((G.restrP 1 (SimplexCategory.δ i) 1 1).map u) := by
    intro i z h
    refine fix _ ?_
    have h' := congrArg (fun w : ComposableArrows (Core (ComposableArrows (G.cat 1 0 1 1) 1)) 0 ↦
      (w.obj 0).of) (h.trans ((congrArg _ (L.stringObj_eq z)).trans
        (coreNerve_map_objChain_degenerate _ _ _)))
    exact deg (B := G.cat 1 0 1 1) h'
  have hu : FixesEnds u := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
    exacts [keyP hP.2, keyP hP.1, keyQ (congrArg Subtype.val hQ.2),
      keyQ (congrArg Subtype.val hQ.1), keyS (congrArg (fun w ↦ w.1.1) hS.2),
      keyS (congrArg (fun w ↦ w.1.1) hS.1)]
  refine ⟨u, hu, ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₁ h₀ h₁ ?_))⟩
  change edgeHom t = eqToHom h₀ ≫ u ≫ eqToHom h₁.symm
  simp [u]

-- Four nested spaces of morphisms make the unifications long.
set_option maxHeartbeats 1000000 in
/-- A 4-morphism between two functors is that of one transformation. -/
theorem bijective_stringFour (hL : L.IsExhaustive) :
    Function.Bijective fun η : F.1 ⟶ F'.1 ↦ L.stringFour η := by
  refine ⟨fun η η' h ↦ (hL.four_bijective F F').1 (Subtype.ext (arrowChain_injective
    ((L.stringFour_val η).symm.trans ((congrArg (fun w ↦ w.1.1.1.1) h).trans
      (L.stringFour_val η'))))), fun v ↦ ?_⟩
  obtain ⟨w, hw, hv⟩ := exists_fixesEnds_stringFourHom v
  obtain ⟨η, hη⟩ := (hL.four_bijective F F').2 ⟨w, hw⟩
  refine ⟨η, Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext ?_)))⟩
  exact (L.stringFour_val η).trans ((congrArg arrowChain (congrArg Subtype.val hη)).trans hv.symm)

/-- The space of 4-morphisms between two functors is discrete. -/
theorem isEqToHom_stringFour_edge
    (β : ((Hom (L.stringThree F) (L.stringThree F')).obj (op (MultiSimplex.zero 0))) _⦋1⦌) :
    IsEqToHom (imageEdge (((((G.stringChart.hom (L.stringObj A) (L.stringObj B)).hom
      (L.stringOne C) (L.stringOne D)).hom (L.stringTwo M) (L.stringTwo N)).hom
        (L.stringThree F) (L.stringThree F')).incl (MultiSimplex.zero 0)) β) := by
  have h := (((((G.stringChart.hom (L.stringObj A) (L.stringObj B)).hom
    (L.stringOne C) (L.stringOne D)).hom (L.stringTwo M) (L.stringTwo N)).hom
      (L.stringThree F) (L.stringThree F')).fixed_edge (MultiSimplex.zero 0) β).2
  refine isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)
  have := fun i ↦ IsEqToHom.app (isEqToHom_core_iff.1 (h i)) (0 : Fin 1)
  fin_cases a
  · exact IsEqToHom.of_map_of_eq_id restr_id (this 1)
  · exact IsEqToHom.of_map_of_eq_id restr_id (this 0)

/-- Transformations are the components of the space of 4-morphisms. -/
theorem bijective_π₀_stringFour (hL : L.IsExhaustive) (F F' : S.Three M N) :
    Function.Bijective fun η : F.1 ⟶ F'.1 ↦ SSet.π₀.mk (L.stringFour η) :=
  (bijective_π₀_mk_of_edges _ (NerveChart.injective _ _) isEqToHom_stringFour_edge).comp
    (bijective_stringFour hL)

/-- The component of the 4-morphism of a transformation is contractible. -/
theorem isWeakEquivalence_stringFour_component (η : F.1 ⟶ F'.1) :
    Canon.IsWeakEquivalence
      (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (L.stringFour η)} : SSet)) :=
  isWeakEquivalence_terminal_component _ (NerveChart.injective _ _) isEqToHom_stringFour_edge _

end CellLabels4

end BraidedDualizability.BrTensModel

end
