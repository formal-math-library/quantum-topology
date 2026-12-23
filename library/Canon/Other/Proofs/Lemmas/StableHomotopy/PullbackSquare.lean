import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelHomotopies
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreNull

/-!
# Homotopy pullbacks of spectra

The homotopy pullback of `f : E ⟶ G` and `s : F ⟶ G` is formed in each level: a point of `E`, a
point of `F` and a path between their images. When `s` is a stable equivalence so is the projection
to `E`: a loop over a null loop is homotopic to one in the homotopy fibre of `s`, which is stably
trivial.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F G X : Spectrum}

/-- The points of a level of the homotopy pullback. -/
abbrev PullbackSpace (f : E ⟶ G) (s : F ⟶ G) (n : ℕ) : Type :=
  {p : (E.space n × F.space n) × C(I, G.space n) //
    p.2 0 = f.app n p.1.1 ∧ p.2 1 = s.app n p.1.2}

/-- The structure maps of the homotopy pullback, applied pointwise to the path. -/
def pullbackStructure (f : E ⟶ G) (s : F ⟶ G) {n : ℕ} (q : I × PullbackSpace f s n) :
    PullbackSpace f s (n + 1) :=
  ⟨((E.structureMap n (q.1, q.2.1.1.1), F.structureMap n (q.1, q.2.1.1.2)),
    ⟨fun u => G.structureMap n (q.1, q.2.1.2 u),
      (map_continuous _).comp (continuous_const.prodMk (map_continuous q.2.1.2))⟩),
    (congrArg (fun z => G.structureMap n (q.1, z)) q.2.2.1).trans (f.comm n q.1 _).symm,
    (congrArg (fun z => G.structureMap n (q.1, z)) q.2.2.2).trans (s.comm n q.1 _).symm⟩

theorem continuous_pullbackStructure (f : E ⟶ G) (s : F ⟶ G) (n : ℕ) :
    Continuous (pullbackStructure f s : I × PullbackSpace f s n → PullbackSpace f s (n + 1)) := by
  have hp : Continuous fun q : I × PullbackSpace f s n => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  refine (Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_).subtype_mk _
  · exact (map_continuous _).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_fst).comp hp))
  · exact (map_continuous _).comp
      (continuous_fst.prodMk ((continuous_snd.comp continuous_fst).comp hp))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (map_continuous (G.structureMap n)).comp ((continuous_fst.comp continuous_fst).prodMk
      (((continuous_snd.comp hp).comp continuous_fst).eval continuous_snd))

/-- The homotopy pullback of two maps of spectra, formed in each level. -/
def pullbackSquare (f : E ⟶ G) (s : F ⟶ G) : Spectrum where
  space n := TopCat.of (PullbackSpace f s n)
  base n := ⟨((E.base n, F.base n), ContinuousMap.const _ (G.base n)), (f.map_base n).symm,
    (s.map_base n).symm⟩
  structureMap n := ⟨pullbackStructure f s, continuous_pullbackStructure f s n⟩
  structureMap_collapse n t (p : PullbackSpace f s n) h := by
    have h' : t = 0 ∨ t = 1 ∨ p.1 = ((E.base n, F.base n), ContinuousMap.const _ (G.base n)) :=
      h.imp id (Or.imp id fun e => congrArg Subtype.val e)
    refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (ContinuousMap.ext fun u => ?_))
    · exact E.structureMap_collapse n _ _ (h'.imp id (Or.imp id fun e => congrArg (·.1.1) e))
    · exact F.structureMap_collapse n _ _ (h'.imp id (Or.imp id fun e => congrArg (·.1.2) e))
    · exact G.structureMap_collapse n _ _ (h'.imp id (Or.imp id fun e => congrArg (·.2 u) e))

/-- The projection of the homotopy pullback to the first factor. -/
def pullbackFst (f : E ⟶ G) (s : F ⟶ G) : pullbackSquare f s ⟶ E where
  app n := ⟨fun p : PullbackSpace f s n => p.1.1.1,
    (continuous_fst.comp continuous_fst).comp continuous_subtype_val⟩
  map_base _ := rfl
  comm _ _ _ := rfl

/-- The projection of the homotopy pullback to the second factor. -/
def pullbackSnd (f : E ⟶ G) (s : F ⟶ G) : pullbackSquare f s ⟶ F where
  app n := ⟨fun p : PullbackSpace f s n => p.1.1.2,
    (continuous_snd.comp continuous_fst).comp continuous_subtype_val⟩
  map_base _ := rfl
  comm _ _ _ := rfl

/-- The homotopy between the two composites around the homotopy pullback. -/
def pullbackHomotopy (f : E ⟶ G) (s : F ⟶ G) : pullbackSquare f s ⟶ G.paths where
  app n := ⟨fun p : PullbackSpace f s n => p.1.2, continuous_snd.comp continuous_subtype_val⟩
  map_base _ := rfl
  comm _ _ _ := rfl

theorem pullbackHomotopy_zero (f : E ⟶ G) (s : F ⟶ G) :
    pullbackHomotopy f s ≫ G.pathsEval 0 = pullbackFst f s ≫ f :=
  Hom.ext (funext fun n => ContinuousMap.ext fun p => (show PullbackSpace f s n from p).2.1)

theorem pullbackHomotopy_one (f : E ⟶ G) (s : F ⟶ G) :
    pullbackHomotopy f s ≫ G.pathsEval 1 = pullbackSnd f s ≫ s :=
  Hom.ext (funext fun n => ContinuousMap.ext fun p => (show PullbackSpace f s n from p).2.2)

/-- The map into the homotopy pullback given by two maps and a homotopy of the composites. -/
def pullbackLift (f : E ⟶ G) (s : F ⟶ G) (a : X ⟶ E) (b : X ⟶ F) (H : X ⟶ G.paths)
    (h₀ : H ≫ G.pathsEval 0 = a ≫ f) (h₁ : H ≫ G.pathsEval 1 = b ≫ s) :
    X ⟶ pullbackSquare f s where
  app n := ⟨fun x => (⟨((a.app n x, b.app n x), H.app n x),
      DFunLike.congr_fun (congrFun (congrArg Hom.app h₀) n) x,
      DFunLike.congr_fun (congrFun (congrArg Hom.app h₁) n) x⟩ : PullbackSpace f s n),
    (((a.app n).continuous.prodMk (b.app n).continuous).prodMk (H.app n).continuous).subtype_mk _⟩
  map_base n := Subtype.ext (Prod.ext (Prod.ext (a.map_base n) (b.map_base n)) (H.map_base n))
  comm n t x := Subtype.ext (Prod.ext (Prod.ext (a.comm n t x) (b.comm n t x)) (H.comm n t x))

/-- The homotopy fibre of the second map in the homotopy pullback, over the base points of the
first source. -/
def fibreToPullback (f : E ⟶ G) (s : F ⟶ G) : homotopyFibre s ⟶ pullbackSquare f s where
  app n := ⟨fun p : FibreSpace s n => (⟨((E.base n, p.1.1), p.1.2),
      p.2.1.trans (f.map_base n).symm, p.2.2⟩ : PullbackSpace f s n),
    ((continuous_const.prodMk (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  map_base _ := rfl
  comm n _ _ := Subtype.ext (Prod.ext
    (Prod.ext (E.structureMap_collapse n _ _ (.inr (.inr rfl))).symm rfl) rfl)

/-- A loop of the homotopy pullback with null first projection is homotopic to one in the
homotopy fibre of the second map. -/
theorem exists_homotopic_fibreToPullback (f : E ⟶ G) (s : F ⟶ G) {n m : ℕ}
    (g : Ω^ (Fin m) ((pullbackSquare f s).space n) ((pullbackSquare f s).base n))
    (h : GenLoop.Homotopic (mapLoop (pullbackFst f s) g) GenLoop.const) :
    ∃ d, GenLoop.Homotopic g (mapLoop (fibreToPullback f s) d) := by
  obtain ⟨H⟩ := h
  let P : (Fin m → I) → PullbackSpace f s n := fun y => g y
  have hP : Continuous fun y => (P y).1 := continuous_subtype_val.comp g.1.continuous
  let W : (Fin m → I) × ℝ → G.space n := fun q =>
    if q.2 ≤ 0 then f.app n (H (Set.projIcc 0 1 zero_le_one (-q.2), q.1))
    else (P q.1).1.2 (Set.projIcc 0 1 zero_le_one q.2)
  have hW : Continuous W := by
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun q hq => ?_
    · exact (map_continuous _).comp ((map_continuous H).comp
        ((continuous_projIcc.comp continuous_snd.neg).prodMk continuous_fst))
    · exact ((continuous_snd.comp hP).comp continuous_fst).eval
        (continuous_projIcc.comp continuous_snd)
    · rw [hq, neg_zero, Set.projIcc_left]
      exact (congrArg (f.app n) (H.apply_zero q.1)).trans (P q.1).2.1.symm
  have hW0 : ∀ (t : I) y, W (y, -(t : ℝ)) = f.app n (H (t, y)) := fun t y => by
    simp only [W, neg_nonpos.2 t.2.1, if_true, neg_neg, Set.projIcc_val]
  have hW1 : ∀ y, W (y, 1) = s.app n (P y).1.1.2 := fun y => by
    simp only [W, not_le.2 zero_lt_one, if_false, Set.projIcc_right]
    exact (P y).2.2
  have hWb : ∀ y ∈ Cube.boundary (Fin m), ∀ u, W (y, u) = G.base n := fun y hy u => by
    have e : P y = (pullbackSquare f s).base n := g.2 y hy
    simp only [W]
    split_ifs
    · rw [H.eq_fst _ hy]
      change f.app n (P y).1.1.1 = _
      rw [e]
      exact f.map_base n
    · rw [e]
      rfl
  let Φ : I × (Fin m → I) → PullbackSpace f s n := fun q =>
    ⟨((H q, (P q.2).1.1.2),
      ⟨fun u => W (q.2, -(q.1 : ℝ) + (u : ℝ) * (1 + (q.1 : ℝ))),
        hW.comp (continuous_const.prodMk (continuous_const.add
          (continuous_subtype_val.mul continuous_const)))⟩),
      (congrArg (fun u : ℝ => W (q.2, u)) (by simp)).trans (hW0 q.1 q.2),
      (congrArg (fun u : ℝ => W (q.2, u)) (by simp)).trans (hW1 q.2)⟩
  have hΦ : Continuous Φ := by
    refine (((map_continuous H).prodMk (((continuous_snd.comp continuous_fst).comp hP).comp
      continuous_snd)).prodMk ?_).subtype_mk _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have ht : Continuous fun q : (I × (Fin m → I)) × I => ((q.1.1 : I) : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact hW.comp ((continuous_snd.comp continuous_fst).prodMk
      (ht.neg.add ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.add ht))))
  have he : ∀ y, H (1, y) = E.base n := fun y => H.apply_one y
  let d : Ω^ (Fin m) ((homotopyFibre s).space n) ((homotopyFibre s).base n) :=
    ⟨⟨fun y => (⟨((Φ (1, y)).1.1.2, (Φ (1, y)).1.2),
        (Φ (1, y)).2.1.trans ((congrArg (f.app n) (he y)).trans (f.map_base n)),
        (Φ (1, y)).2.2⟩ : FibreSpace s n),
      ((((continuous_snd.comp continuous_fst).comp continuous_subtype_val).prodMk
        (continuous_snd.comp continuous_subtype_val)).comp
          (hΦ.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
      fun y hy => Subtype.ext (Prod.ext
        (congrArg (fun p : PullbackSpace f s n => p.1.1.2) (g.2 y hy))
        (ContinuousMap.ext fun u => hWb y hy _))⟩
  refine ⟨d, ⟨⟨⟨⟨Φ, hΦ⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩⟩
  · refine Subtype.ext (Prod.ext (Prod.ext (H.apply_zero y) rfl) (ContinuousMap.ext fun u => ?_))
    change W (y, -((0 : I) : ℝ) + (u : ℝ) * (1 + ((0 : I) : ℝ))) = (P y).1.2 u
    rw [Set.Icc.coe_zero, neg_zero, zero_add, add_zero, mul_one]
    rcases eq_or_ne u 0 with rfl | hu
    · exact (congrArg (fun a : ℝ => W (y, a)) neg_zero.symm).trans
        ((hW0 0 y).trans ((congrArg (f.app n) (H.apply_zero y)).trans (P y).2.1.symm))
    · have hu' : ¬ (u : ℝ) ≤ 0 := fun h => hu (Subtype.ext (le_antisymm h u.2.1))
      simp only [W, hu', if_false, Set.projIcc_val]
  · exact Subtype.ext (Prod.ext (Prod.ext (he y) rfl) rfl)
  · have e : P y = (pullbackSquare f s).base n := g.2 y hy
    change Φ (t, y) = P y
    refine Subtype.ext (Prod.ext (Prod.ext ((H.eq_fst t hy).trans rfl) rfl)
      (ContinuousMap.ext fun u => (hWb y hy _).trans ?_))
    rw [e]
    rfl

/-- A stable equivalence gives a homotopy pullback whose projection to the other source is a
stable equivalence. -/
theorem pullbackFst_mem (f : E ⟶ G) {s : F ⟶ G} (hs : stableEquivalences s) :
    stableEquivalences (pullbackFst f s) := by
  intro k
  refine ⟨(injective_iff_map_eq_zero ((homotopyGroupFunctor k).map (pullbackFst f s)).hom).2
      fun (c : (pullbackSquare f s).StableHomotopyGroup k) hc => ?_, fun c => ?_⟩
  · obtain ⟨a⟩ := c
    obtain ⟨j, hj⟩ : IsEventuallyNull (a.map (pullbackFst f s)) :=
      (congrArg isNullClass hc).mpr ⟨0, .refl _⟩
    rw [← Representative.map_suspendIter] at hj
    refine (StableHomotopyGroup.mk_suspendIter j a).symm.trans ?_
    generalize a.suspendIter j = b at hj ⊢
    obtain ⟨n, m, h, g⟩ := b
    obtain ⟨d, hd⟩ := exists_homotopic_fibreToPullback f s g hj
    refine (Quot.sound (Step.homotopic h hd)).trans ?_
    have hid : stableEquivalences (𝟙 G) := fun k => by
      rw [stableHomotopyMap_id]
      exact Function.bijective_id
    have hF : Subsingleton ((homotopyFibre s).StableHomotopyGroup k) :=
      have := subsingleton_stableHomotopy_fibre_id G k
      (fibreMap_mem (φ := s) (φ' := 𝟙 G) (a := s) (b := 𝟙 G) rfl hs hid k).1.subsingleton
    exact (congrArg (stableHomotopyMap (fibreToPullback f s) k)
      (hF.elim (StableHomotopyGroup.mk ⟨n, m, h, d⟩) 0)).trans (stableHomotopyMap_zero _ _)
  · obtain ⟨a⟩ := c
    obtain ⟨⟨b⟩, hb⟩ := (hs k).2 (stableHomotopyMap f k (StableHomotopyGroup.mk a))
    obtain ⟨i, j, hij⟩ := exists_areHomotopic_of_mk_eq
      (a := a.map f) (b := b.map s) hb.symm
    rw [← Representative.map_suspendIter, ← Representative.map_suspendIter] at hij
    suffices ∀ (a' : E.Representative k) (b' : F.Representative k),
        Representative.AreHomotopic (a'.map f) (b'.map s) →
        ∃ d, stableHomotopyMap (pullbackFst f s) k d = StableHomotopyGroup.mk a' by
      obtain ⟨d, hd⟩ := this _ _ hij
      exact ⟨d, hd.trans (StableHomotopyGroup.mk_suspendIter i a)⟩
    rintro ⟨n, m, h, g⟩ ⟨n', m', h', g'⟩ ⟨n₀, m₀, h₀, f₀, g₀, H, ea, eb⟩
    obtain ⟨rfl, ea⟩ := Sigma.mk.inj ea
    obtain ⟨rfl, ea⟩ := Sigma.mk.inj (eq_of_heq ea)
    obtain rfl := congrArg PSigma.snd (eq_of_heq ea)
    obtain ⟨rfl, eb⟩ := Sigma.mk.inj eb
    obtain ⟨rfl, eb⟩ := Sigma.mk.inj (eq_of_heq eb)
    obtain rfl := congrArg PSigma.snd (eq_of_heq eb)
    obtain ⟨H⟩ := H
    let q : Ω^ (Fin _) ((pullbackSquare f s).space _) ((pullbackSquare f s).base _) :=
      ⟨⟨fun y => (⟨((g y, g' y), ⟨fun t => H (t, y), (map_continuous H).comp
          (continuous_id.prodMk continuous_const)⟩), H.apply_zero y, H.apply_one y⟩ :
          PullbackSpace f s _),
        ((g.1.continuous.prodMk g'.1.continuous).prodMk
          ((ContinuousMap.curry ⟨fun y : (Fin _ → I) × I => H (y.2, y.1), (map_continuous H).comp
            (continuous_snd.prodMk continuous_fst)⟩).continuous)).subtype_mk _⟩,
        fun y hy => Subtype.ext (Prod.ext (Prod.ext (g.2 y hy) (g'.2 y hy))
          (ContinuousMap.ext fun t => (H.eq_fst t hy).trans
            ((congrArg (f.app _) (g.2 y hy)).trans (f.map_base _))))⟩
    exact ⟨StableHomotopyGroup.mk ⟨_, _, h, q⟩, congrArg StableHomotopyGroup.mk
      (congrArg (fun l => (⟨_, _, h, l⟩ : E.Representative k)) (GenLoop.ext _ _ fun _ => rfl))⟩

end Spectrum

end StableHomotopy

end Canon

end
