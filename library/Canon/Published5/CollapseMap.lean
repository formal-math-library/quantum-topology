import Canon.Published5.ManifoldGamma
import Canon.Published5.SpectrumCollapse

/-!
# The collapse map of Γ-spaces

The collapse map from the Madsen–Tillmann spectrum `MTθ(d)` to the spectrum of manifolds is a map of
infinite loop spaces. Both sides are Γ-spaces: at `⟨m⟩` there is a wedge of `m` copies of the Thom
spaces on the one side and there are tuples of `m` disjoint manifolds on the other. An affine plane
in the copy `i` of the wedge goes to the tuple that has it as the entry `i` and is empty elsewhere.

## Main definitions

* `Published5.DisjointManifolds.single i M`: the tuple with the one non-empty entry `M`.
* `Published5.wedgeToTuples f`: the map from the wedges of copies of a spectrum to the spectra of
  tuples given by a map to the spectrum of manifolds.
* `Published5.collapseMap θ k`: the collapse map of Γ-spaces.
-/

open Bundle CategoryTheory CobordismProgram Function HigherBord HigherCat Set
open scoped unitInterval

noncomputable section

namespace Published5

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open scoped Classical in
/-- The tuple with `M` as the entry of `i` and empty other entries; it is the empty tuple if `i` is
the base point of `⟨m⟩`. -/
def DisjointManifolds.single {m : ℕ} (i : Fin (m + 1)) (M : ManifoldSpace F E d V) :
    DisjointManifolds F E d V (Fin m) where
  part S := if i ∈ Fin.succ '' S then M else .empty
  isDisjointUnion S T h := by
    rw [image_union]
    by_cases hS : i ∈ Fin.succ '' S
    · have hT : i ∉ Fin.succ '' T :=
        disjoint_left.1 ((disjoint_image_iff (Fin.succ_injective m)).2 h) hS
      rw [if_pos hS, if_neg hT, if_pos (.inl hS)]
      exact M.isDisjointUnion_empty_right
    · simp only [mem_union, hS, false_or]
      exact ManifoldSpace.isDisjointUnion_empty_left _

/-- The tuple is empty when `M` is empty or `i` is the base point. -/
theorem DisjointManifolds.part_single_eq_empty {m : ℕ} {i : Fin (m + 1)} {M : ManifoldSpace F E d V}
    (h : M = .empty ∨ i = 0) (S : Set (Fin m)) : (single i M).part S = .empty := by
  rcases h with rfl | rfl
  · exact ite_self _
  · exact if_neg fun ⟨j, _, hj⟩ => Fin.succ_ne_zero j hj

/-- A pointed map moves the entry along. -/
theorem DisjointManifolds.map_single {m m' : ℕ} {f : Fin (m + 1) → Fin (m' + 1)} (hf : f 0 = 0)
    (i : Fin (m + 1)) (M : ManifoldSpace F E d V) : map f (single i M) = single (f i) M := by
  classical
  refine DisjointManifolds.ext (funext fun S => if_congr ?_ rfl rfl)
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact hβ
  · intro h
    obtain ⟨β, rfl⟩ : ∃ β : Fin m, β.succ = i := Fin.exists_succ_eq.2 fun h0 => by
      rw [h0, hf] at h
      obtain ⟨j, -, hj⟩ := h
      exact Fin.succ_ne_zero j hj
    exact ⟨β, h, rfl⟩

variable {B : SequentialSpectrum.{0}} {k : ℕ}

/-- The map from the wedge of `m` copies of a spectrum `B` to the spectrum of `m`-tuples of disjoint
manifolds given by a map from `B` to the spectrum of manifolds: on the copy `i` it is this map, to
the tuples with empty entries outside `i`. -/
def wedgeToTuple (f : B ⟶ spectrumShift (manifoldSpectrum F E d) k) (m : ℕ) :
    B.smash (Fin (m + 1)) 0 ⟶ spectrumShift (tupleSpectrum F E d m) k where
  app N := ⟨Quot.lift (fun p : B.space N × Fin (m + 1) =>
      DisjointManifolds.single p.2 (SequentialSpectrum.Hom.app f N p.1)) fun p q h => by
        have key : ∀ p : B.space N × Fin (m + 1), B.IsCollapsed _ {0} N p →
            SequentialSpectrum.Hom.app f N p.1 = ManifoldSpace.empty ∨ p.2 = 0 := fun p hp =>
          hp.imp (fun h => (congrArg _ h).trans (f.app_base N)) id
        exact DisjointManifolds.ext (funext fun S =>
          (DisjointManifolds.part_single_eq_empty (key p h.1) S).trans
            (DisjointManifolds.part_single_eq_empty (key q h.2) S).symm),
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun i =>
      DisjointManifolds.continuous_of_part fun S => by
        by_cases h : i ∈ Fin.succ '' S
        · exact (SequentialSpectrum.Hom.app f N).continuous.congr fun x => (if_pos h).symm
        · exact continuous_const.congr fun x => (if_neg h).symm)⟩
  app_base N := DisjointManifolds.ext (funext fun S =>
    DisjointManifolds.part_single_eq_empty (.inr rfl) S)
  app_structMap N t := Quot.ind fun p => DisjointManifolds.ext (funext fun S => by
    by_cases h : p.2 ∈ Fin.succ '' S
    · exact (if_pos h).trans ((f.app_structMap N t p.1).trans
        (congrArg (fun M => suspendManifold F E d (k + N) (t, M)) (if_pos h).symm))
    · exact (if_neg h).trans (((manifoldSpectrum F E d).structMap_base (k + N) t).symm.trans
        (congrArg (fun M => suspendManifold F E d (k + N) (t, M)) (if_neg h).symm)))

/-- These maps are natural in `⟨m⟩`. -/
def wedgeToTuples (f : B ⟶ spectrumShift (manifoldSpectrum F E d) k) :
    smashFiniteSet B ⟶ tupleSpectra F E d ⋙ shiftFunctor k where
  app m := wedgeToTuple f m
  naturality _ _ g := SequentialSpectrum.hom_ext fun _ => Quot.ind fun p =>
    (DisjointManifolds.map_single g.hom.map_point p.2 _).symm

section Theta

variable {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The **collapse map of Γ-spaces**, from the Γ-space of the infinite loop space of the shifted
Madsen–Tillmann spectrum `Σ^k MTθ(d)` to that of the loops of `d`-manifolds with a `θ`-structure.
At `⟨m⟩` it sends loops in a wedge of `m` copies of the Thom spaces of planes to loops of `m`-tuples
of disjoint manifolds: a point `(x, v)` of the copy `i` goes to the affine plane given by `x` and
`v` as the entry `i`, and the other entries are empty.

See more: schommer-pries-invertible-tft p.30
See more: schommer-pries-invertible-tft p.52
Convention: the map L of Theorem 4.9 in the limit over p, with Γ-spaces in place of algebras over the little cubes; θ is any continuous map to the infinite Grassmannian. -/
def collapseMap (k : ℕ) : infiniteLoopGamma (spectrumShift (madsenTillmann θ) k) ⟶
    manifoldGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d k :=
  Functor.whiskerRight (wedgeToTuples (spectrumShiftMap (spectrumCollapse θ) k)) infiniteLoop

end Theta

end Published5
