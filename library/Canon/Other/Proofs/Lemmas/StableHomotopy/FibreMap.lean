import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreBoundary
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereYoneda
import Canon.Other.Proofs.StableHomotopy.HomotopyGroup

/-!
# Maps of homotopy fibres

A commutative square of maps of spectra induces a map of the homotopy fibres. By exactness of
the sequence `Ω E → Ω F → fib → E → F` in stable homotopy it is a stable equivalence when the
two maps of the square between sources and between targets are.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F E' F' : Spectrum}

/-- The map of homotopy fibres of a commutative square. -/
def fibreMap {φ : E ⟶ F} {φ' : E' ⟶ F'} (a : E ⟶ E') (b : F ⟶ F') (w : φ ≫ b = a ≫ φ') :
    homotopyFibre φ ⟶ homotopyFibre φ' where
  app n := ⟨fun p : FibreSpace φ n => (⟨(a.app n p.1.1, (b.app n).comp p.1.2),
      (congrArg (b.app n) p.2.1).trans (b.map_base n),
      (congrArg (b.app n) p.2.2).trans
        (congrArg (fun f : E ⟶ F' => f.app n p.1.1) w)⟩ : FibreSpace φ' n),
    (((map_continuous (a.app n)).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((ContinuousMap.continuous_postcomp (b.app n)).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  map_base n := Subtype.ext (Prod.ext (a.map_base n)
    (ContinuousMap.ext fun _ => b.map_base n))
  comm n _ _ := Subtype.ext (Prod.ext (a.comm n _ _) (ContinuousMap.ext fun _ => b.comm n _ _))

/-- The map induced on stable homotopy by a map of spectra, as a homomorphism. -/
abbrev stableHomotopyHom (φ : E ⟶ F) (k : ℤ) :
    E.StableHomotopyGroup k →+ F.StableHomotopyGroup k :=
  AddMonoidHom.mk' _ (stableHomotopyMap_add φ)

/-- The maps on stable homotopy keep zero. -/
theorem stableHomotopyMap_zero (φ : E ⟶ F) (k : ℤ) : stableHomotopyMap φ k 0 = 0 :=
  map_zero ((homotopyGroupFunctor k).map φ).hom

/-- A class killed by a map has a representative whose image is null at its own stage. -/
theorem exists_rep_null (φ : E ⟶ F) {k : ℤ} {c : E.StableHomotopyGroup k}
    (h : stableHomotopyMap φ k c = 0) :
    ∃ a : E.Representative k, StableHomotopyGroup.mk a = c ∧
      GenLoop.Homotopic (mapLoop φ a.loop) GenLoop.const := by
  obtain ⟨b⟩ := c
  obtain ⟨j, hj⟩ : IsEventuallyNull (b.map φ) := (congrArg isNullClass h).mpr ⟨0, .refl _⟩
  rw [← Representative.map_suspendIter] at hj
  exact ⟨b.suspendIter j, StableHomotopyGroup.mk_suspendIter j b, hj⟩

/-- Maps with a common composite agree on classes. -/
theorem stableHomotopyMap_square {φ : E ⟶ F} {b : F ⟶ F'} {a : E ⟶ E'} {φ' : E' ⟶ F'}
    (w : φ ≫ b = a ≫ φ') (k : ℤ) (c : E.StableHomotopyGroup k) :
    stableHomotopyMap b k (stableHomotopyMap φ k c) =
      stableHomotopyMap φ' k (stableHomotopyMap a k c) := by
  have e := congrFun (congrArg (fun f : E ⟶ F' => stableHomotopyMap f k) w) c
  simpa only [stableHomotopyMap_comp, Function.comp_apply] using e

/-- The trivial map is zero on stable homotopy. -/
theorem stableHomotopyMap_trivialMap (k : ℤ) (c : E.StableHomotopyGroup k) :
    stableHomotopyMap (trivialMap E F) k c = 0 := by
  obtain ⟨a⟩ := c
  exact mk_const_eq a.dim_eq _

/-- The composite with the projection of the fibre is zero on stable homotopy. -/
theorem stableHomotopyMap_fibreProjection (φ : E ⟶ F) (k : ℤ)
    (c : (homotopyFibre φ).StableHomotopyGroup k) :
    stableHomotopyMap φ k (stableHomotopyMap (fibreProjection φ) k c) = 0 := by
  let H : homotopyFibre φ ⟶ F.paths :=
    { app := fun n => ⟨fun p : FibreSpace φ n => p.1.2,
        continuous_snd.comp continuous_subtype_val⟩
      map_base := fun _ => rfl
      comm := fun _ _ _ => rfl }
  have h1 : H ≫ F.pathsEval 1 = fibreProjection φ ≫ φ :=
    Hom.ext (funext fun n => ContinuousMap.ext fun p => (show FibreSpace φ n from p).2.2)
  have h0 : H ≫ F.pathsEval 0 = trivialMap _ _ :=
    Hom.ext (funext fun n => ContinuousMap.ext fun p => (show FibreSpace φ n from p).2.1)
  have e := congrArg (fun u => inducedMap u k c) (Q_map_eq_of_homotopy H h0 h1)
  simp only [inducedMap_Q, stableHomotopyMap_comp, Function.comp_apply,
    stableHomotopyMap_trivialMap] at e
  exact e.symm

/-- A class of the fibre with zero projection comes from the loops of the target. -/
theorem exists_fibreBoundary_eq (φ : E ⟶ F) {k : ℤ}
    (c : (homotopyFibre φ).StableHomotopyGroup k)
    (hc : stableHomotopyMap (fibreProjection φ) k c = 0) :
    ∃ d, stableHomotopyMap (fibreBoundary φ) k d = c := by
  obtain ⟨⟨n, m, h, g⟩, e, hj⟩ := exists_rep_null _ hc
  obtain ⟨L, hL⟩ := exists_homotopic_fibreLoopOfTarget φ g hj
  refine ⟨.mk ⟨n, m, h, F.reloop L⟩, Eq.trans ?_ e⟩
  refine Eq.trans (congrArg StableHomotopyGroup.mk ?_) (Quot.sound (Step.homotopic h hL)).symm
  exact congrArg (fun l => (⟨n, m, h, l⟩ : (homotopyFibre φ).Representative k))
    (mapLoop_fibreBoundary_reloop φ L)

/-- Exactness at the loops of the target: what dies in the fibre comes from the loops of the
source. -/
theorem exists_loopMap_eq (φ : E ⟶ F) {k : ℤ} (c : F.loop.StableHomotopyGroup k)
    (hc : stableHomotopyMap (fibreBoundary φ) k c = 0) :
    ∃ d, stableHomotopyMap (loopMap φ) k d = c := by
  obtain ⟨⟨n, m, h, g⟩, e₀, hj⟩ := exists_rep_null _ hc
  have hg : GenLoop.Homotopic (fibreLoopOfTarget φ (F.deloop g)) GenLoop.const := by
    rw [← mapLoop_fibreBoundary_reloop, reloop_deloop]
    exact hj
  obtain ⟨M, hM⟩ := exists_homotopic_mapLoop_of_null φ (F.deloop g) hg
  refine ⟨.mk ⟨n, m, h, E.reloop M⟩, Eq.trans ?_ e₀⟩
  refine (Quot.sound (Step.homotopic h ?_)).symm
  have e : mapLoop (loopMap φ) (E.reloop M) = F.reloop (mapLoop φ M) :=
    GenLoop.ext _ _ fun _ => Path.ext (funext fun _ => rfl)
  rw [e]
  have := homotopic_reloop hM
  rwa [reloop_deloop] at this

/-- A commutative square whose two sides are stable equivalences induces a stable equivalence of
homotopy fibres. -/
theorem fibreMap_mem {φ : E ⟶ F} {φ' : E' ⟶ F'} {a : E ⟶ E'} {b : F ⟶ F'}
    (w : φ ≫ b = a ≫ φ') (ha : stableEquivalences a) (hb : stableEquivalences b) :
    stableEquivalences (fibreMap a b w) := by
  intro k
  have sp : fibreMap a b w ≫ fibreProjection φ' = fibreProjection φ ≫ a := rfl
  have sc : fibreBoundary φ ≫ fibreMap a b w = loopMap b ≫ fibreBoundary φ' := by
    refine Hom.ext (funext fun n => ContinuousMap.ext fun (p : Path _ _) => ?_)
    exact Subtype.ext (Prod.ext (a.map_base n) (ContinuousMap.ext fun s => rfl))
  have sl : loopMap φ ≫ loopMap b = loopMap a ≫ loopMap φ' := by
    refine Hom.ext (funext fun n =>
      ContinuousMap.ext fun (p : Path _ _) => Path.ext (funext fun s => ?_))
    exact congrArg (fun f : E ⟶ F' => f.app n (p s)) w
  have hδ : ∀ d,
      stableHomotopyMap (fibreBoundary φ) k (stableHomotopyMap (loopMap φ) k d) = 0 := fun d => by
    have e := congrArg (fun u => inducedMap u k d) (Q_loopMap_fibreBoundary φ)
    simpa only [inducedMap_Q, stableHomotopyMap_comp, Function.comp_apply,
      stableHomotopyMap_trivialMap] using e
  refine ⟨(injective_iff_map_eq_zero ((homotopyGroupFunctor k).map (fibreMap a b w)).hom).2
      fun (c : (homotopyFibre φ).StableHomotopyGroup k) hc => ?_,
    fun c' => ?_⟩
  · have hp : stableHomotopyMap (fibreProjection φ) k c = 0 := by
      apply (ha k).1
      rw [stableHomotopyMap_zero, ← stableHomotopyMap_square sp]
      exact (congrArg _ hc).trans (stableHomotopyMap_zero _ _)
    obtain ⟨d, rfl⟩ := exists_fibreBoundary_eq φ c hp
    obtain ⟨e', he'⟩ := exists_loopMap_eq φ' (stableHomotopyMap (loopMap b) k d)
      ((stableHomotopyMap_square sc k d).symm.trans hc)
    obtain ⟨e, rfl⟩ := (loopMap_mem ha k).2 e'
    obtain rfl : stableHomotopyMap (loopMap φ) k e = d :=
      (loopMap_mem hb k).1 ((stableHomotopyMap_square sl k e).trans he')
    exact hδ e
  · obtain ⟨e, he⟩ := (ha k).2 (stableHomotopyMap (fibreProjection φ') k c')
    have hφ : stableHomotopyMap φ k e = 0 := by
      apply (hb k).1
      rw [stableHomotopyMap_zero, stableHomotopyMap_square w, he, stableHomotopyMap_fibreProjection]
    obtain ⟨d, rfl⟩ :=
      exists_fibreProjection_eq φ (n := (-k).toNat) (m := k.toNat) e (by omega) hφ
    let Φ : (homotopyFibre φ).StableHomotopyGroup k →+ (homotopyFibre φ').StableHomotopyGroup k :=
      ((homotopyGroupFunctor k).map (fibreMap a b w)).hom
    let p' : (homotopyFibre φ').StableHomotopyGroup k →+ E'.StableHomotopyGroup k :=
      ((homotopyGroupFunctor k).map (fibreProjection φ')).hom
    have hp : p' (c' - Φ d) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact he.symm.trans (stableHomotopyMap_square sp k d).symm
    obtain ⟨l', hl'⟩ := exists_fibreBoundary_eq φ' _ hp
    obtain ⟨l, rfl⟩ := (loopMap_mem hb k).2 l'
    refine ⟨d + stableHomotopyMap (fibreBoundary φ) k l, ?_⟩
    rw [stableHomotopyMap_add, stableHomotopyMap_square sc, hl']
    exact add_sub_cancel _ _

end Spectrum

end StableHomotopy

end Canon

end
