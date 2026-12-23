/-
Tests of Khovanov's cube of bimodules of a tangle diagram.
-/
import Canon.Lemmas.Links3.Khovanov.OneCrossing
import Canon.Published3.ArcAlgebra.BimoduleCube

/-!
# The cube of bimodules, tested

* A labelling of the circles has the number of the labels `X` minus that of the labels `1` as its
  degree, raised by `n` and lowered by the number of the crossings with the 1-resolution.
* The structure maps are bimodule maps.  They keep the two matchings that close up the diagram, and
  for a diagram with one crossing they are the product or the coproduct of `A`.
* Khovanov's complex of a tangle diagram is made from this cube: with the signs of the orientation
  cube it is the skew-commutative cube in the complex.
-/

namespace Published3.ArcAlgebra.BimoduleCubeSanity

open CategoryTheory KhovanovArc TangleB RightGradedModuleCat

variable {m n : ℕ}

/-- A labelling of the circles has the number of the labels `X` minus that of the labels `1` as its
degree, raised by `n` and lowered by the number of the crossings with the 1-resolution. -/
theorem single_mem_deg_iff (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m)
    (L : Finset D.Crossing) (ℓ : Circle D (resolutionAt D L) a c → Bool) (d : ℤ) :
    (Pi.single ⟨(a, c), ℓ⟩ (1 : ℤ) : Generator D (resolutionAt D L) → ℤ) ∈
        ((bimoduleCube D).obj L).deg d ↔
      d = (Finset.univ.filter (ℓ · = true)).card - (Finset.univ.filter (ℓ · = false)).card +
        n - L.card := by
  have key : Generator.degree (D := D) (s := resolutionAt D L) ⟨(a, c), ℓ⟩ = d - (0 - L.card) ↔
      d = (Finset.univ.filter (ℓ · = true)).card - (Finset.univ.filter (ℓ · = false)).card +
        n - L.card := by
    change ((Finset.univ.filter (ℓ · = true)).card - (Finset.univ.filter (ℓ · = false)).card + n =
      d - (0 - L.card) : Prop) ↔ _
    omega
  refine Iff.trans ⟨fun h => h ⟨(a, c), ℓ⟩ ?_, fun h v hv => ?_⟩ key
  · exact (Pi.single_eq_same (M := fun _ => ℤ) _ _).trans_ne one_ne_zero
  · rwa [of_not_not fun h' => hv (Pi.single_eq_of_ne (M := fun _ => ℤ) h' 1)]

/-- The structure maps are maps of bimodules: they commute with the actions of the two arc
algebras. -/
theorem map_smul (D : PD (2 * n) (2 * m)) (L : Finset D.Crossing) (k : D.Crossing) (hk : k ∉ L)
    (x : ArcAlgebra m) (y : (ArcAlgebra n)ᵐᵒᵖ) (v : ((bimoduleCube D).obj L).carrier) :
    ((bimoduleCube D).map L k hk).1 (x • y • v) = x • y • ((bimoduleCube D).map L k hk).1 v := by
  rw [((bimoduleCube D).map L k hk).2.1, ((bimoduleCube D).map L k hk).2.2.1]

/-- The structure map on a labelling of the circles of the closure by `a` and `c`: it keeps `a` and
`c` and is the saddle on the circles. -/
theorem map_single (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m)
    (L : Finset D.Crossing) (k : D.Crossing) (hk : k ∉ L)
    (ℓ : Circle D (resolutionAt D L) a c → Bool) (a' : Matching n) (c' : Matching m)
    (ℓ' : Circle D (resolutionAt D (insert k L)) a' c' → Bool) :
    ((bimoduleCube D).map L k hk).1 (Pi.single ⟨(a, c), ℓ⟩ (1 : ℤ)) ⟨(a', c'), ℓ'⟩ =
      if h : a' = a ∧ c' = c then
        saddleSurfaceCoeff D (resolutionAt D L) (resolutionAt D (insert k L)) k a c ℓ
          (h.1 ▸ h.2 ▸ ℓ')
      else 0 :=
  congrFun (Matrix.single_one_vecMul _ _) _

/-- When the saddle of a crossing makes one circle of two, the structure map is the product of `A`,
with `1 ⊗ 1 ↦ 1`, `1 ⊗ X ↦ X` and `X ⊗ X ↦ 0`; when it makes two circles of one, the structure map
is the coproduct, with `1 ↦ 1 ⊗ X + X ⊗ 1` and `X ↦ X ⊗ X`. -/
theorem map_oneCrossing (t : Bool) (a c : Matching 1) (k : (OneCrossing.diagram t).Crossing)
    (hk : k ∉ (∅ : Finset (OneCrossing.diagram t).Crossing))
    (ℓ : Circle (OneCrossing.diagram t) (resolutionAt (OneCrossing.diagram t) ∅) a c → Bool)
    (ℓ' : Circle (OneCrossing.diagram t) (resolutionAt (OneCrossing.diagram t) (insert k ∅)) a c →
      Bool) :
    ((bimoduleCube (OneCrossing.diagram t)).map ∅ k hk).1 (Pi.single ⟨(a, c), ℓ⟩ (1 : ℤ))
        ⟨(a, c), ℓ'⟩ =
      if (Finset.univ.filter (ℓ' · = true)).card =
        (Finset.univ.filter (ℓ · = true)).card + (if t then 1 else 0) then 1 else 0 :=
  (map_single _ a c ∅ k hk ℓ a c ℓ').trans ((dif_pos ⟨rfl, rfl⟩).trans
    (OneCrossing.saddleSurfaceCoeff_eq t a c k ℓ ℓ'))

/-- **Khovanov's complex is made from this cube.**  The skew-commutative cube in the complex
`KhovanovArc.tangleComplex` has the same bimodules, up to the shift of the whole complex, and the
same structure maps, with the signs of the orientation cube. -/
theorem tangleCube_eq (D : PD (2 * n) (2 * m)) (L : Finset D.Crossing) (k : D.Crossing)
    (hk : k ∉ L) : (tangleCube D 0).obj L = (bimoduleCube D).obj L ∧
      (tangleCube D 0).map L k hk = cubeSign D L k • (bimoduleCube D).map L k hk :=
  ⟨rfl, rfl⟩

end Published3.ArcAlgebra.BimoduleCubeSanity
