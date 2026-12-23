import Canon.Skein.Spider.Basic
import Canon.Skein.Spider.Weight
import Mathlib.Algebra.Star.Free
import Mathlib.LinearAlgebra.Basis.Basic

universe u v w

namespace Spider

structure Clasp (S : Type u) where
  type : S

def ClaspSeq (S : Type u) : Type u := FreeMonoid (Clasp S)

namespace ClaspSeq

variable {S : Type u}

instance instMonoid : Monoid (ClaspSeq S) := inferInstanceAs (Monoid (FreeMonoid (Clasp S)))

instance instStarMul [InvolutiveStar S] : StarMul (ClaspSeq S) where
  star C := FreeMonoid.ofList
    ((FreeMonoid.toList (α := Clasp S) C).reverse.map fun c => ⟨star c.type⟩)
  star_involutive C := by
    simp only [FreeMonoid.toList_ofList, List.map_reverse, List.reverse_reverse, List.map_map,
      Function.comp_def, star_star]
    exact congrArg FreeMonoid.ofList (List.map_id _)
  star_mul C C' := by
    change FreeMonoid.ofList (List.map _
      (FreeMonoid.toList (α := Clasp S) C ++ FreeMonoid.toList (α := Clasp S) C').reverse) = _
    rw [List.reverse_append, List.map_append]
    rfl

def ofTypes (l : List S) : ClaspSeq S := FreeMonoid.ofList (l.map Clasp.mk)

def unclasp [Monoid S] : ClaspSeq S →* S := FreeMonoid.lift Clasp.type

end ClaspSeq

end Spider

namespace LinearSpiderData

open Spider

variable {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
  (D : LinearSpiderData.{u, v, w} S R) {Λ : Type*} [Preorder Λ] (wt : S → Λ)

def compose {a b c : S} (x : D.W (a * b)) (y : D.W (star b * c)) : D.W (a * c) :=
  D.toSpiderData.midStitch a b c
    (cast (congrArg (fun s => (D.W s : Type v)) (by simp only [mul_assoc])) (D.join _ _ x y))

def idWeb (s : S) : D.W (star s * s) :=
  cast (congrArg (fun x => (D.W (star s * x) : Type v)) (star_star s)) (D.bare (star s))

def cutWebs (P : S → Prop) (s c : S) : Set (D.W (s * c)) :=
  {x | ∃ (t : S) (_ : P t) (y : D.W (s * star t)) (z : D.W (star (star t) * c)), x = D.compose y z}

def claspCutWebs (P : S → S → Prop) (C : ClaspSeq S) : Set (D.W (ClaspSeq.unclasp C)) :=
  {x | ∃ (A B : ClaspSeq S) (c : Clasp S) (h : A * ClaspSeq.ofTypes [c.type] * B = C)
    (y : D.W (c.type * (ClaspSeq.unclasp B * ClaspSeq.unclasp A))),
    y ∈ D.cutWebs (P c.type) c.type _ ∧
    x = cast (congrArg (fun s => (D.W s : Type v))
        (by subst h; simp only [map_mul, mul_assoc]; rfl))
      (D.rotate (c.type * ClaspSeq.unclasp B) (ClaspSeq.unclasp A)
        (cast (congrArg (fun s => (D.W s : Type v)) (mul_assoc _ _ _).symm) y))}

def claspKernel (C : ClaspSeq S) : Submodule R (D.W (ClaspSeq.unclasp C)) :=
  Submodule.span R (D.claspCutWebs (fun s t => ¬ wt s ≤ wt t) C)

abbrev ClaspedWebSpace (C : ClaspSeq S) : Type v :=
  D.W (ClaspSeq.unclasp C) ⧸ D.claspKernel wt C

/-- The clasped basis: of the webs `Bs`, for example Kuperberg's basis webs, those that do not
vanish in the clasped web space of `C`. A web of `B₂` that a path of small weight cuts through a
tetravalent vertex vanishes, as a difference of two webs that such paths cut through strands alone.

See more: kuperberg-spiders p.17
Convention: for `A₁`, `A₂` and `B₂` these are the source's basis webs, whose clasps are all non-convex; for `G₂`, where basis webs with a partly convex clasp need not vanish, this is not the basis of the source. -/
def claspedBasis (C : ClaspSeq S) (Bs : Set (D.W (ClaspSeq.unclasp C))) :
    Set (D.W (ClaspSeq.unclasp C)) :=
  Bs \ D.claspKernel wt C

/-- The clasped basis as a basis of the clasped web space of `C`: the classes of the members of a
basis `b` of the web space that do not vanish, if those that vanish span the kernel.

See more: kuperberg-spiders p.17
Convention: the source takes for `b` its basis of webs, which satisfies `hb` for `A₁`, `A₂` and `B₂`; for other bases of the web space, the members that do not vanish may become equal. -/
noncomputable def claspedBasisRel (C : ClaspSeq S) {ι : Type*}
    (b : Module.Basis ι R (D.W (ClaspSeq.unclasp C)))
    (hb : D.claspKernel wt C ≤ Submodule.span R (Set.range b ∩ D.claspKernel wt C)) :
    Module.Basis {i // b i ∉ D.claspKernel wt C} R (D.ClaspedWebSpace wt C) :=
  .mk (v := fun i => (D.claspKernel wt C).mkQ (b i))
    ((b.linearIndependent.comp _ Subtype.val_injective).map (by
      rw [Submodule.ker_mkQ, Set.range_comp]
      refine (b.linearIndependent.disjoint_span_image
        (t := {i | b i ∈ D.claspKernel wt C}) ?_).mono_right (hb.trans (Submodule.span_mono ?_))
      · exact Set.disjoint_left.2 (by rintro _ ⟨i, rfl⟩ h; exact i.2 h)
      · rintro _ ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩))
    (by
      rw [← Submodule.range_mkQ (D.claspKernel wt C), ← Submodule.map_top, ← b.span_eq,
        Submodule.map_span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : b i ∈ D.claspKernel wt C
      · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hi]
        exact zero_mem _
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

structure InternalClasp (s : S) where
  val : D.W (star s * s)
  compose_self : D.compose val val = val
  compose_eq_zero (t : S) (_ : wt t < wt s) (x : D.W (star s * t)) : D.compose val x = 0
  sub_idWeb_mem : val - D.idWeb s ∈ Submodule.span R
    {x | ∃ (t : S) (_ : wt t < wt s) (y : D.W (star s * t)) (z : D.W (star t * s)),
      x = D.compose y z}

def claspedCabling {s : S} (P : D.InternalClasp wt s) (w : D.W (star s * s)) : D.W 1 :=
  D.stitch (star s) 1 (cast (congrArg (fun x => (D.W x : Type v)) (by rw [star_star, mul_one]))
    (D.compose w P.val))

end LinearSpiderData

namespace Kuperberg

open Spider

def IsSegregatedClasp (c : Clasp (FreeMonoid ℤˣ)) : Prop := IsSegregated (FreeMonoid.toList c.type)

def IsSegregatedB2G2 (c : Clasp (FreeMonoid ℕ)) : Prop :=
  ∃ n k : ℕ, FreeMonoid.toList c.type = List.replicate n 1 ++ List.replicate k 2

def IsReverseSegregatedB2G2 (c : Clasp (FreeMonoid ℕ)) : Prop :=
  ∃ n k : ℕ, FreeMonoid.toList c.type = List.replicate k 2 ++ List.replicate n 1

def g2StrandWeight (s : FreeMonoid ℕ) : G2Weight :=
  ![((FreeMonoid.toList s).count 1 : ℤ), ((FreeMonoid.toList s).count 2 : ℤ)]

def g2ClaspKernel {R : Type*} [CommRing R] (D : LinearSpiderData (FreeMonoid ℕ) R)
    (C : ClaspSeq (FreeMonoid ℕ)) : Submodule R (D.W (ClaspSeq.unclasp C)) :=
  Submodule.span R (D.claspCutWebs (fun s t => g2StrandWeight t < g2StrandWeight s) C)

end Kuperberg
