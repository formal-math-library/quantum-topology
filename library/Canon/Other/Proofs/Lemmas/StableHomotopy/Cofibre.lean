import Canon.Other.Proofs.Lemmas.StableHomotopy.HomotopicMaps
import Canon.Other.Proofs.StableHomotopy.LoopSuspension
import Mathlib.Topology.CompactOpen

/-!
# The mapping cone of a map of spectra

The cone is formed in each level: the target with the reduced cone on the source glued along the
map. The inclusion of the target carries a homotopy from the composite with the map to the
constant map, and the cone is universal for maps of the target with such a homotopy.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory

variable {E F E' F' E'' F'' T : Spectrum}

/-- The identifications in a level of the mapping cone: the bottom of the cone is glued along the
map, the top and the segment over the base point go to the base point. -/
inductive CofibreRel (φ : E ⟶ F) (n : ℕ) :
    (I × E.space n) ⊕ F.space n → (I × E.space n) ⊕ F.space n → Prop
  | bottom (x : E.space n) : CofibreRel φ n (.inl (0, x)) (.inr (φ.app n x))
  | top (x : E.space n) : CofibreRel φ n (.inl (1, x)) (.inr (F.base n))
  | segment (s : I) : CofibreRel φ n (.inl (s, E.base n)) (.inr (F.base n))

/-- The points of a level of the mapping cone. -/
abbrev CofibreSpace (φ : E ⟶ F) (n : ℕ) : Type :=
  Quot (CofibreRel φ n)

/-- The cone on the source in the mapping cone. -/
def coneMap (φ : E ⟶ F) (n : ℕ) : C(I × E.space n, CofibreSpace φ n) :=
  ⟨fun p => Quot.mk _ (.inl p), continuous_quot_mk.comp continuous_inl⟩

/-- The target in the mapping cone. -/
def coneTarget (φ : E ⟶ F) (n : ℕ) : C(F.space n, CofibreSpace φ n) :=
  ⟨fun y => Quot.mk _ (.inr y), continuous_quot_mk.comp continuous_inr⟩

theorem coneMap_zero (φ : E ⟶ F) {n : ℕ} (x : E.space n) :
    coneMap φ n (0, x) = coneTarget φ n (φ.app n x) :=
  Quot.sound (.bottom x)

theorem coneMap_one (φ : E ⟶ F) {n : ℕ} (x : E.space n) :
    coneMap φ n (1, x) = coneTarget φ n (F.base n) :=
  Quot.sound (.top x)

theorem coneMap_base (φ : E ⟶ F) {n : ℕ} (s : I) :
    coneMap φ n (s, E.base n) = coneTarget φ n (F.base n) :=
  Quot.sound (.segment s)

/-- A property of the points of the cone holds everywhere when it holds on both pieces. -/
theorem cofibre_induction {φ : E ⟶ F} {n : ℕ} {P : CofibreSpace φ n → Prop}
    (cone : ∀ s x, P (coneMap φ n (s, x))) (target : ∀ y, P (coneTarget φ n y))
    (c : CofibreSpace φ n) : P c := by
  obtain ⟨⟨s, x⟩ | y⟩ := c
  · exact cone s x
  · exact target y

/-- A function on a product with the cone is continuous when it is on both pieces. -/
theorem continuous_of_cofibre {φ : E ⟶ F} {n : ℕ} {Y Z : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [TopologicalSpace Z] {g : Y × CofibreSpace φ n → Z}
    (hc : Continuous fun p : Y × (I × E.space n) => g (p.1, coneMap φ n p.2))
    (ht : Continuous fun p : Y × F.space n => g (p.1, coneTarget φ n p.2)) : Continuous g := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  refine Homeomorph.prodSumDistrib.symm.comp_continuous_iff'.1 ?_
  exact continuous_sum_dom.2 ⟨hc, ht⟩

/-- The map out of a level of the cone given on the two pieces. -/
def cofibreLift {φ : E ⟶ F} {n : ℕ} {Z : Type*} [TopologicalSpace Z] (g : C(I × E.space n, Z))
    (f : C(F.space n, Z)) (h₀ : ∀ x, g (0, x) = f (φ.app n x))
    (h₁ : ∀ x, g (1, x) = f (F.base n)) (hb : ∀ s, g (s, E.base n) = f (F.base n)) :
    C(CofibreSpace φ n, Z) :=
  ⟨Quot.lift (Sum.elim g f) (by rintro _ _ (x | x | s) <;> simp [h₀, h₁, hb]),
    isQuotientMap_quot_mk.continuous_iff.2 (g.continuous.sumElim f.continuous)⟩

/-- The structure maps of the cone, on points. -/
def cofibreStructure (φ : E ⟶ F) (n : ℕ) (q : I × CofibreSpace φ n) : CofibreSpace φ (n + 1) :=
  Quot.lift (Sum.elim (fun p => coneMap φ (n + 1) (p.1, E.structureMap n (q.1, p.2)))
      fun y => coneTarget φ (n + 1) (F.structureMap n (q.1, y))) (by
    rintro _ _ (x | x | s) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [coneMap_zero, φ.comm]
    · rw [coneMap_one, F.structureMap_collapse n _ _ (.inr (.inr rfl))]
    · rw [E.structureMap_collapse n _ _ (.inr (.inr rfl)), coneMap_base,
        F.structureMap_collapse n _ _ (.inr (.inr rfl))]) q.2

theorem continuous_cofibreStructure (φ : E ⟶ F) (n : ℕ) :
    Continuous (cofibreStructure φ n) :=
  continuous_of_cofibre
    ((coneMap φ (n + 1)).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      ((E.structureMap n).continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
    ((coneTarget φ (n + 1)).continuous.comp (F.structureMap n).continuous)

/-- The mapping cone of a map of spectra, formed in each level. -/
def cofibre (φ : E ⟶ F) : Spectrum where
  space n := TopCat.of (CofibreSpace φ n)
  base n := coneTarget φ n (F.base n)
  structureMap n := ⟨cofibreStructure φ n, continuous_cofibreStructure φ n⟩
  structureMap_collapse n t (c : CofibreSpace φ n) h := by
    rcases or_assoc.2 h with ht | rfl
    · induction c using cofibre_induction with
      | cone s x =>
        exact (congrArg (fun z => coneMap φ (n + 1) (s, z)) (E.structureMap_collapse n t x
          (ht.imp_right .inl))).trans (coneMap_base φ s)
      | target y =>
        exact congrArg (coneTarget φ (n + 1)) (F.structureMap_collapse n t y (ht.imp_right .inl))
    · exact congrArg (coneTarget φ (n + 1)) (F.structureMap_collapse n t _ (.inr (.inr rfl)))

/-- The inclusion of the target in the cone. -/
def cofibreInclusion (φ : E ⟶ F) : F ⟶ cofibre φ where
  app n := coneTarget φ n
  map_base _ := rfl
  comm _ _ _ := rfl

/-- The homotopy from the composite of the map with the inclusion to the constant map. -/
def cofibreHomotopy (φ : E ⟶ F) : E ⟶ (cofibre φ).paths where
  app n := ⟨fun x => (⟨fun s => coneMap φ n (s, x), (coneMap φ n).continuous.comp
      (continuous_id.prodMk continuous_const)⟩ : C(I, CofibreSpace φ n)),
    ContinuousMap.continuous_of_continuous_uncurry _
      ((coneMap φ n).continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  map_base n := ContinuousMap.ext fun s => coneMap_base φ s
  comm _ _ _ := rfl

theorem cofibreHomotopy_zero (φ : E ⟶ F) :
    cofibreHomotopy φ ≫ (cofibre φ).pathsEval 0 = φ ≫ cofibreInclusion φ :=
  Hom.ext (funext fun _ => ContinuousMap.ext fun x => coneMap_zero φ x)

theorem cofibreHomotopy_one (φ : E ⟶ F) :
    cofibreHomotopy φ ≫ (cofibre φ).pathsEval 1 = trivialMap E (cofibre φ) :=
  Hom.ext (funext fun _ => ContinuousMap.ext fun x => coneMap_one φ x)

/-- The maps out of the cone are determined by their values on the two pieces. -/
theorem cofibre_hom_ext {φ : E ⟶ F} {u v : cofibre φ ⟶ T}
    (hc : ∀ n (s : I) (x : E.space n),
      u.app n (coneMap φ n (s, x)) = v.app n (coneMap φ n (s, x)))
    (ht : cofibreInclusion φ ≫ u = cofibreInclusion φ ≫ v) : u = v :=
  Hom.ext (funext fun n => ContinuousMap.ext fun (c : CofibreSpace φ n) => by
    induction c using cofibre_induction with
    | cone s x => exact hc n s x
    | target y => exact DFunLike.congr_fun (congrFun (congrArg Hom.app ht) n) y)

/-- A point of the paths of a spectrum as a path. -/
abbrev pathOf {n : ℕ} (p : T.paths.space n) : C(I, T.space n) := p

/-- The map out of the cone given by a map of the target and a homotopy from its restriction to
the constant map. -/
def cofibreDesc (φ : E ⟶ F) (ψ : F ⟶ T) (H : E ⟶ T.paths)
    (h₀ : H ≫ T.pathsEval 0 = φ ≫ ψ) (h₁ : H ≫ T.pathsEval 1 = trivialMap E T) :
    cofibre φ ⟶ T where
  app n := cofibreLift
    ⟨fun p => pathOf (H.app n p.2) p.1,
      Continuous.eval (F := C(I, T.space n))
        ((H.app n).continuous.comp continuous_snd) continuous_fst⟩
    (ψ.app n) (fun x => DFunLike.congr_fun (congrFun (congrArg Hom.app h₀) n) x)
    (fun x => (DFunLike.congr_fun (congrFun (congrArg Hom.app h₁) n) x).trans (ψ.map_base n).symm)
    (fun s => (congrArg (fun p => pathOf p s) (H.map_base n)).trans (ψ.map_base n).symm)
  map_base n := ψ.map_base n
  comm n t c := by
    induction c using cofibre_induction with
    | cone s x => exact congrArg (fun p => pathOf p s) (H.comm n t x)
    | target y => exact ψ.comm n t y

/-- The map of cones of a commutative square. -/
def cofibreMap {φ : E ⟶ F} {φ' : E' ⟶ F'} (a : E ⟶ E') (b : F ⟶ F') (w : φ ≫ b = a ≫ φ') :
    cofibre φ ⟶ cofibre φ' :=
  cofibreDesc φ (b ≫ cofibreInclusion φ') (a ≫ cofibreHomotopy φ')
    (by rw [Category.assoc, cofibreHomotopy_zero, ← Category.assoc, ← w, Category.assoc])
    (by
      rw [Category.assoc, cofibreHomotopy_one]
      rfl)

theorem cofibreInclusion_map {φ : E ⟶ F} {φ' : E' ⟶ F'} (a : E ⟶ E') (b : F ⟶ F')
    (w : φ ≫ b = a ≫ φ') :
    cofibreInclusion φ ≫ cofibreMap a b w = b ≫ cofibreInclusion φ' :=
  rfl

theorem cofibreMap_id (φ : E ⟶ F) (w : φ ≫ 𝟙 F = 𝟙 E ≫ φ) :
    cofibreMap (𝟙 E) (𝟙 F) w = 𝟙 (cofibre φ) :=
  cofibre_hom_ext (fun _ _ _ => rfl) rfl

theorem cofibreMap_comp {φ : E ⟶ F} {φ' : E' ⟶ F'} {φ'' : E'' ⟶ F''} (a : E ⟶ E') (b : F ⟶ F')
    (w : φ ≫ b = a ≫ φ') (a' : E' ⟶ E'') (b' : F' ⟶ F'') (w' : φ' ≫ b' = a' ≫ φ'')
    (w'' : φ ≫ (b ≫ b') = (a ≫ a') ≫ φ'') :
    cofibreMap a b w ≫ cofibreMap a' b' w' = cofibreMap (a ≫ a') (b ≫ b') w'' :=
  cofibre_hom_ext (fun _ _ _ => rfl) rfl

/-- The composite of the map with the inclusion of the target is trivial in the stable homotopy
category. -/
theorem Q_comp_cofibreInclusion (φ : E ⟶ F) :
    stableEquivalences.Q.map (φ ≫ cofibreInclusion φ) =
      stableEquivalences.Q.map (trivialMap E (cofibre φ)) :=
  Q_map_eq_of_homotopy (cofibreHomotopy φ) (cofibreHomotopy_zero φ) (cofibreHomotopy_one φ)

end Spectrum

end StableHomotopy

end Canon

end
