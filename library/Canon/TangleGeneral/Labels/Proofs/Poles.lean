import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.TangleGeneral.Labels.Proofs.GluedSides

/-!
# Maps out of the paths starting at one of the two poles

An extended simplex of paths starting at `v` or `-v` starts at one of them throughout, so these
simplices are the disjoint union of those at the two poles, and maps out of them into a Kan
complex are the pairs of maps out of any models of the two parts.

## Main results

* `TangleGeneral.Sides.startsIn_pair`: the decomposition.
* `TangleGeneral.Sides.isWeakEquivalence_lift_pre_poles`: maps out of the two parts.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed HigherCat
  CobordismLow Metric Simplicial Opposite Limits

noncomputable section

namespace TangleGeneral.Sides

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e v : sphere (0 : V) 1)

/-- **A simplex of paths starts at one pole throughout.** -/
theorem startsIn_pair :
    PathsTo.startsIn e {v} ⊔ PathsTo.startsIn e {-v} = PathsTo.startsIn e {v, -v} := by
  refine le_antisymm (fun c σ hσ => hσ.elim (fun h s => Or.inl (h s)) (fun h s => Or.inr (h s)))
    fun c σ hσ => ?_
  let f : C(HigherBord.ExtSimplex c.unop.len, sphere (0 : V) 1) :=
    (⟨PathsTo.start, PathsTo.continuous_start⟩ : C(PathsTo e, sphere (0 : V) 1)).comp σ
  have := HigherBord.ExtSimplex.pathConnectedSpace c.unop.len
  have hc : {s | f s = v} = {s | f s ≠ -v} := by
    ext s
    refine ⟨fun h h' => ne_neg_of_mem_unit_sphere ℝ v (h.symm.trans h'), fun h => ?_⟩
    exact (hσ s).resolve_right h
  have hclopen : IsClopen {s | f s = v} :=
    ⟨isClosed_eq f.continuous continuous_const,
      hc ▸ (isClosed_eq f.continuous continuous_const).isOpen_compl⟩
  rcases isClopen_iff.1 hclopen with h | h
  · exact Or.inr fun s => (hσ s).resolve_left fun hs => Set.eq_empty_iff_forall_notMem.1 h s hs
  · exact Or.inl fun s => Set.eq_univ_iff_forall.1 h s

/-- The simplices at the two poles are disjoint. -/
theorem startsIn_inf_eq_bot : PathsTo.startsIn e {v} ⊓ PathsTo.startsIn e {-v} = ⊥ :=
  le_antisymm (fun _ _ hσ => ne_neg_of_mem_unit_sphere ℝ v
    ((hσ.1 (HigherBord.ExtSimplex.vertex 0)).symm.trans (hσ.2 _))) bot_le

/-- **Maps out of the simplices at the two poles** into a Kan complex are pairs of maps out of
any models of the two parts. -/
theorem isWeakEquivalence_lift_pre_poles {A B E : SSet.{0}} [SSet.KanComplex E]
    {f : A ⟶ extComplex (PathsTo.StartsAt e {v})} {g : B ⟶ extComplex (PathsTo.StartsAt e {-v})}
    (hf : HigherCat.IsWeakEquivalence f) (hg : HigherCat.IsWeakEquivalence g)
    (h₁ : ({v} : Set (sphere (0 : V) 1)) ⊆ {v, -v})
    (h₂ : ({-v} : Set (sphere (0 : V) 1)) ⊆ {v, -v}) :
    Canon.IsWeakEquivalence
      (lift ((pre (f ≫ extSing.map (PathsTo.startsAtIncl h₁))).app E)
        ((pre (g ≫ extSing.map (PathsTo.startsAtIncl h₂))).app E)) := by
  have hle₁ : PathsTo.startsIn e {v} ≤ PathsTo.startsIn e {v, -v} :=
    fun _ _ hσ s => h₁ (hσ s)
  have hle₂ : PathsTo.startsIn e {-v} ≤ PathsTo.startsIn e {v, -v} :=
    fun _ _ hσ s => h₂ (hσ s)
  have sq := Canon.isPullback_pre_app (SSet.Subcomplex.BicartSq.isPushout
    (A₁ := (⊥ : (extComplex (PathsTo e)).Subcomplex)) (A₂ := PathsTo.startsIn e {v})
    (A₃ := PathsTo.startsIn e {-v}) (A₄ := PathsTo.startsIn e {v, -v})
    ⟨startsIn_pair e v, startsIn_inf_eq_bot e v⟩) E
  have hterm : ∀ {K : SSet.{0}}
      (s t : K ⟶ (ihom ((⊥ : (extComplex (PathsTo e)).Subcomplex) : SSet.{0})).obj E), s = t :=
    fun s t => uncurry_injective (SSet.hom_ext fun c => ConcreteCategory.hom_ext _ _ fun x =>
      (x.1.2 : False).elim)
  have hiso : IsIso (lift ((pre (SSet.Subcomplex.homOfLE hle₁)).app E)
      ((pre (SSet.Subcomplex.homOfLE hle₂)).app E)) := by
    refine ⟨sq.lift (fst _ _) (snd _ _) (hterm _ _), sq.hom_ext ?_ ?_,
      CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, sq.lift_fst, lift_fst, Category.id_comp]
    · rw [Category.assoc, sq.lift_snd, lift_snd, Category.id_comp]
    · rw [Category.assoc, lift_fst, sq.lift_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, sq.lift_snd, Category.id_comp]
  have hpair : lift ((pre (f ≫ extSing.map (PathsTo.startsAtIncl h₁))).app E)
      ((pre (g ≫ extSing.map (PathsTo.startsAtIncl h₂))).app E) =
      (pre (PathsTo.startsInIso e {v, -v}).inv).app E ≫
        lift ((pre (SSet.Subcomplex.homOfLE hle₁)).app E)
          ((pre (SSet.Subcomplex.homOfLE hle₂)).app E) ≫
        ((pre (f ≫ (PathsTo.startsInIso e {v}).hom)).app E ⊗ₘ
          (pre (g ≫ (PathsTo.startsInIso e {-v}).hom)).app E) := by
    rw [lift_map, comp_lift]
    simp only [← NatTrans.comp_app, ← pre_map, Category.assoc]
    rfl
  rw [hpair]
  refine (Canon.IsWeakEquivalence.of_isIso (PathsTo.startsInIso e {v, -v}).inv).pre_app.comp
    ((Canon.IsWeakEquivalence.of_isIso _).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (HigherCat.isWeakEquivalence_tensorHom_of_kanComplex ?_ ?_)))
  · exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
      ((((HigherCat.Bridge.isWeakEquivalence_iff _).2 hf).comp
        (Canon.IsWeakEquivalence.of_isIso _)).pre_app)
  · exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
      ((((HigherCat.Bridge.isWeakEquivalence_iff _).2 hg).comp
        (Canon.IsWeakEquivalence.of_isIso _)).pre_app)

end TangleGeneral.Sides
