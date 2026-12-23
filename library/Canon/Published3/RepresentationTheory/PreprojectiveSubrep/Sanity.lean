/-
Tests for the submodules and quotients of modules over the preprojective algebra of a quiver.
-/
import Canon.Published3.RepresentationTheory.PreprojectiveSubrep
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Tests for the submodules and quotients of modules over the preprojective algebra of a quiver

* The kernels and the images of the homomorphisms are submodules, and every submodule is the kernel
  of the projection onto its quotient.
* The universal property of the quotient, and its dimension at every vertex.
* The submodules of the module `edge`: there is one with a nonzero space at the socle alone and none
  with a nonzero space at the top alone. -/

namespace Published3.PreprojectiveSubrepSanity

open PreprojectiveRep

universe u v v' w w'

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{v'} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] {M : PreprojectiveRep.{u, v, v', w} k Q}
  {L : PreprojectiveRep.{u, v, v', w'} k Q}

/-- The kernel of a homomorphism. -/
def ker (f : Hom M L) : Subrep M where
  space i := LinearMap.ker (f.app i)
  le_comap_map {i j} a x hx := by
    have h1 := LinearMap.congr_fun (f.app_comp_map a) x
    exact h1.trans ((congrArg (L.map a) hx).trans (map_zero _))

/-- The image of a homomorphism. -/
def range (f : Hom M L) : Subrep L where
  space i := LinearMap.range (f.app i)
  le_comap_map {i j} a := by
    rintro _ ⟨x, rfl⟩
    exact ⟨M.map a x, LinearMap.congr_fun (f.app_comp_map a) x⟩

/-- The kernel of the projection onto the quotient. -/
theorem ker_mkQ (N : Subrep M) (i : Q) : (ker N.mkQ).space i = N.space i :=
  Submodule.ker_mkQ _

/-- The projection is surjective. -/
theorem mkQ_surjective (N : Subrep M) (i : Q) : Function.Surjective (N.mkQ.app i) :=
  Submodule.mkQ_surjective _

/-- The universal property of the quotient. -/
theorem quotient_universal (N : Subrep M) (f : Hom M L) (hf : ∀ i, ∀ x ∈ N.space i, f.app i x = 0) :
    ∃! g : Hom N.quotient L, ∀ i x, g.app i (N.mkQ.app i x) = f.app i x := by
  refine ⟨⟨fun i => (N.space i).liftQ (f.app i) (hf i), fun {i j} a => ?_⟩, fun i x => rfl, ?_⟩
  · exact Submodule.linearMap_qext _ (f.app_comp_map a)
  · exact fun g hg => Hom.ext (funext fun i =>
      Submodule.linearMap_qext _ (LinearMap.ext fun x => hg i x))

/-- The dimension of the quotient at a vertex. -/
theorem finrank_quotient (N : Subrep M) (i : Q) : Module.finrank k (N.quotient.space i) +
    Module.finrank k (N.space i) = Module.finrank k (M.space i) :=
  Submodule.finrank_quotient_add_finrank _

/-- The vertices of a quiver with one arrow, from `tail` to `head`. -/
inductive Edge
  | tail | head
deriving DecidableEq

instance : Fintype Edge := ⟨{.tail, .head}, fun i => by cases i <;> decide⟩

instance : Quiver Edge := ⟨fun i j => PLift (i = .tail ∧ j = .head)⟩

instance (i j : Edge) : Fintype (i ⟶ j) := inferInstanceAs (Fintype (PLift (i = .tail ∧ j = .head)))

/-- The module for one arrow that has the field at both vertices, the identity along the arrow and
zero in the other direction. -/
def edge (k : Type u) [Field k] : PreprojectiveRep.{u, 0, 0, u} k Edge where
  space _ := k
  map a := a.elim (fun _ => LinearMap.id) fun _ => 0
  sum_map_comp_map _ := Finset.sum_eq_zero fun ⟨_, a⟩ _ => by
    cases a
    · exact smul_zero _
    · exact smul_zero _

/-- The submodules of the module `edge`. -/
theorem edge_subrep (k : Type u) [Field k] :
    (∃ N : Subrep (edge k), N.space .tail = ⊥ ∧ N.space .head = ⊤) ∧
    ∀ N : Subrep (edge k), N.space .tail = ⊤ → N.space .head = ⊤ := by
  refine ⟨⟨⟨fun i => if i = .tail then ⊥ else ⊤, fun {i j} a x hx => ?_⟩, ?_, ?_⟩, fun N h => ?_⟩
  · rcases a with ⟨rfl, rfl⟩ | a
    · trivial
    · change (0 : k) ∈ (if j = .tail then ⊥ else ⊤ : Submodule k k)
      exact zero_mem _
  · rfl
  · rfl
  · have h1 (x : (edge k).space .tail) : (edge k).map (.inl ⟨rfl, rfl⟩) x ∈ N.space .head :=
      N.le_comap_map (.inl ⟨rfl, rfl⟩) (h ▸ Submodule.mem_top)
    exact top_unique fun x _ => h1 x

end Published3.PreprojectiveSubrepSanity
