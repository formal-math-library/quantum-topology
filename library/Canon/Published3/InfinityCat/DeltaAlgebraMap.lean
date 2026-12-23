/-
The map of infinity-categories of algebras induced by a lax monoidal functor.
-/
import Canon.InfinityCat.DeltaAlgebra

/-!
# Images of algebras under lax monoidal functors

A lax monoidal functor between infinity-categories with `n` compatible tensor products carries
algebras to algebras, and maps of algebras to maps of algebras.  This gives a map between the
simplicial sets of algebras.

## Main definitions

* `Published3.deltaAlgMap`: the map of simplicial sets of algebras induced by a lax monoidal
  functor.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace Published3

variable {n : ℕ} {O C D : SSet.{u}} {π : O ⟶ NDelta.{u} n} {p : C ⟶ NDelta.{u} n}
  {q : D ⟶ NDelta.{u} n} {F : C ⟶ D}

/-- An algebra followed by a lax monoidal functor is an algebra. -/
theorem isDeltaAlg_comp {A : O ⟶ C} (hA : IsDeltaAlg π p A) (hF : IsDeltaAlg p q F) :
    IsDeltaAlg π q (A ≫ F) := by
  obtain ⟨rfl, hA⟩ := hA
  exact ⟨by rw [Category.assoc, hF.1], fun e he hi => hF.2 _ (hA e he hi) hi⟩

/-- The image of the simplicial set of algebras under composition with a lax monoidal functor
consists of algebras. -/
theorem range_deltaAlg_le (π : O ⟶ NDelta.{u} n) (hF : IsDeltaAlg p q F) :
    Subcomplex.range ((DeltaAlg π p).ι ≫ (ihom O).map F) ≤ DeltaAlg π q := by
  rintro k _ ⟨⟨x, hx, hx'⟩, rfl⟩
  refine ⟨?_, fun v => ?_⟩
  · change ((ihom O).map F ≫ (ihom O).map q).app k x ∈ (Subcomplex.ofSimplex _).obj k
    rw [← Functor.map_comp, hF.1]
    exact hx
  · change ((ihom O).obj D).map v.op (((ihom O).map F).app k x) ∈ _
    rw [← NatTrans.naturality_apply]
    exact isDeltaAlg_comp (hx' v) hF

/-- The map from the simplicial set of `O`-algebras in `C` to the simplicial set of `O`-algebras
in `D` *induced by a lax monoidal functor* `F : C ⟶ D`, a map over the base that sends the
coCartesian edges over inert edges to coCartesian edges.  It is composition with `F`: an algebra
`A` goes to the algebra `A ≫ F`.

Convention: the source has one tensor product, `n = 1`; the map is defined for every `n` and for all maps `π`, `p` and `q` to the base.

See more: gepner-haugseng-enriched p.92 ; gepner-haugseng-enriched p.21 -/
noncomputable def deltaAlgMap (π : O ⟶ NDelta.{u} n) (hF : IsDeltaAlg p q F) :
    (DeltaAlg π p : SSet.{u}) ⟶ DeltaAlg π q :=
  Subcomplex.lift ((DeltaAlg π p).ι ≫ (ihom O).map F) (range_deltaAlg_le π hF)

end Published3
