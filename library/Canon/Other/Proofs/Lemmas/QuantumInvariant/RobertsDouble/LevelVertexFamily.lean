import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.ColouredInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.LevelVertices
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.NetworkValues

/-!
# Vertices in `PSU(2)_k`

The classes of the vertices of Weyl modules of even weight are states and dual states of the
triangles of `PSU(2)_k`; their pairings and tetrahedra are the trihedral and tetrahedral
coefficients.

## Main definitions

* `Canon.RobertsDouble.colourVertex`, `Canon.RobertsDouble.colourCovertex`

## Main results

* `Canon.RobertsDouble.isVertexFamily_colourVertex`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset

namespace Canon

open LusztigSpecialisation NaturalPowers Sl2Level StateSum

variable {k : ℕ}

namespace Sl2Level

/-- A trace with the pivotal structure of `K` gives the scalar of the trace of the class in
`PSU(2)_k`. -/
theorem endScalar_catTrace_proj [HasScalarEnd_o ℂ (𝟙_ (integer k).prop.FullSubcategory)]
    {Y : Tilting k} {P : (integer k).prop ((proj k).obj Y)}
    (f : (⟨_, P⟩ : (integer k).prop.FullSubcategory) ⟶ ⟨_, P⟩) (g : Y ⟶ Y) {c : ℂ}
    (hf : f.hom = (proj k).map g)
    (hg : letI := rankOneRightRigid (ζ := param k); letI := rankOnePivotal (ζ := param k)
      catTrace g = c • 𝟙 (𝟙_ (Tilting k))) :
    endScalar ℂ (catTrace f) = c := by
  have key : ∀ Q : PivotalCategory (Tilting k), Q = tiltingPivotal (param k) →
      letI := Q
      catTrace g = c • 𝟙 (𝟙_ (Tilting k)) := by
    rintro Q rfl
    exact hg
  rw [endScalar_eq_iff]
  refine ObjectProperty.hom_ext _ ?_
  show catTrace f.hom = c • 𝟙 (𝟙_ (Sl2Level k))
  rw [hf]
  refine (NegligibleQuotient.catTrace_map g).trans ?_
  rw [key _ (pivotalCategory_eq k)]
  rfl

end Sl2Level

namespace RobertsDouble

/-- The weight of an even colour. -/
abbrev weight (a : Colour (k + 2)) : ℕ := 2 * (colourIndexEquiv k a : ℕ)

theorem weight_lt (a : Colour (k + 2)) : weight a < k + 2 := by
  have := (colourIndexEquiv k a).2
  unfold weight
  omega

/-- The numbers of strands between the legs of an admissible triple. -/
theorem split_of_isAdmissibleTriple {a b c : Colour (k + 2)}
    (h : IsAdmissibleTriple (k + 2) a.1 b.1 c.1) :
    (weight a + weight b - weight c) / 2 + (weight a + weight c - weight b) / 2 = weight a ∧
      (weight a + weight c - weight b) / 2 + (weight b + weight c - weight a) / 2 = weight c ∧
      (weight a + weight b - weight c) / 2 + (weight b + weight c - weight a) / 2 = weight b := by
  obtain ⟨-, h, -, -⟩ := h
  simp only [← two_mul_colourIndexEquiv] at h
  unfold weight
  omega

/-- The vertex of an admissible triple, as a morphism of tilting modules. -/
def tiltingVertex {a b c : Colour (k + 2)} (h : IsAdmissibleTriple (k + 2) a.1 b.1 c.1) :
    weyl k (weight b) (weight_lt b) ⟶
      weyl k (weight a) (weight_lt a) ⊗ weyl k (weight c) (weight_lt c) :=
  vertexHom _ _ _ (split_of_isAdmissibleTriple h).1 (split_of_isAdmissibleTriple h).2.1
    (split_of_isAdmissibleTriple h).2.2

/-- The reflected vertex of an admissible triple, as a morphism of tilting modules. -/
def tiltingCovertex {a b c : Colour (k + 2)} (h : IsAdmissibleTriple (k + 2) a.1 b.1 c.1) :
    weyl k (weight a) (weight_lt a) ⊗ weyl k (weight c) (weight_lt c) ⟶
      weyl k (weight b) (weight_lt b) :=
  covertexHom _ _ _ (split_of_isAdmissibleTriple h).1 (split_of_isAdmissibleTriple h).2.1
    (split_of_isAdmissibleTriple h).2.2

open Classical in
/-- The state of a triangle of even colours. -/
def colourVertex (a b c : Colour (k + 2)) :
    triangleSpace (colourObj a) (colourObj b) (colourObj c) :=
  if h : IsAdmissibleTriple (k + 2) a.1 b.1 c.1 then
    ObjectProperty.homMk ((proj k).map (tiltingVertex h))
  else 0

open Classical in
/-- The dual state of a triangle of even colours. -/
def colourCovertex (a b c : Colour (k + 2)) :
    dualTriangleSpace (colourObj a) (colourObj b) (colourObj c) :=
  if h : IsAdmissibleTriple (k + 2) a.1 b.1 c.1 then
    ObjectProperty.homMk ((proj k).map (tiltingCovertex h))
  else 0

/-- The loop value at level `k` is `-[2]`. -/
theorem loop_param_eq : loop (param k) = -qInt (param k) 2 := by
  rw [loop_eq]
  simp [qInt, qNat, Finset.sum_range_succ]

/-- The quantum integers below `k + 2` do not vanish. -/
theorem qInt_param_ne_zero (d : ℕ) (h0 : 0 < d) (hd : d < k + 2) : qInt (param k) d ≠ 0 := by
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [qInt_natCast]
  exact qNat_param_ne_zero d hd

variable [IsFiniteSemisimpleSpherical ℂ (integer k).prop.FullSubcategory]

/-- The pairing of the vertices of a triangle is the trihedral coefficient. -/
theorem homTracePairing_colourVertex {a b c : Colour (k + 2)}
    (h : IsAdmissibleTriple (k + 2) a.1 b.1 c.1) :
    homTracePairing ℂ (colourObj b) (colourObj a ⊗ colourObj c) (colourVertex a b c)
        (colourCovertex a b c) = thetaCoefficient (param k) a.1 b.1 c.1 := by
  have h' : IsAdmissibleTriple (k + 2) (weight a) (weight c) (weight b) := by
    simp only [weight, two_mul_colourIndexEquiv, IsAdmissibleTriple, Nat.even_iff] at h ⊢
    omega
  have hv := closureTrace_vertexUp_comp_vertexDown loop_param_eq (qInt_param_ne_zero (k := k))
    (Nat.le_add_left 2 k) (split_of_isAdmissibleTriple h).1 (split_of_isAdmissibleTriple h).2.1
    (split_of_isAdmissibleTriple h).2.2 h'
  have hsymm : thetaCoefficient (param k) (weight a) (weight c) (weight b) =
      thetaCoefficient (param k) a.1 b.1 c.1 := by
    simp only [weight, two_mul_colourIndexEquiv, thetaCoefficient]
    rw [add_right_comm (a.1 : ℕ) c.1 b.1, add_comm (c.1 : ℕ) b.1, add_comm (b.1 : ℕ) a.1,
      add_comm (a.1 : ℕ) c.1]
    ring
  show endScalar ℂ (catTrace (colourVertex a b c ≫ colourCovertex a b c)) = _
  rw [colourVertex, colourCovertex, dif_pos h, dif_pos h]
  exact endScalar_catTrace_proj (P := (colourObj b).property) _
    (tiltingVertex h ≫ tiltingCovertex h) rfl
    ((catTrace_vertexHom_comp _ _ _ (even_two_mul _) _ _ _).trans
      (congrArg (· • _) (hv.trans hsymm)))

/-- The positive tetrahedron of vertices is the tetrahedral coefficient. -/
theorem tetrahedronPos_colourVertex {a b c d e f : Colour (k + 2)}
    (h : IsAdmissibleSextuple (k + 2) a.1 b.1 c.1 d.1 e.1 f.1) :
    tetrahedronPos ℂ (colourVertex d f b) (colourVertex c b a) (colourCovertex d e c)
        (colourCovertex e f a) =
      tetrahedralCoefficient (param k) a.1 b.1 c.1 d.1 e.1 f.1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isAdmissibleSextuple_iff_faces.1 h
  simp only [tetrahedronPos, colourVertex, colourCovertex, dif_pos h₁, dif_pos h₂, dif_pos h₃,
    dif_pos h₄]
  have hv : IsAdmissibleSextuple (k + 2) (weight a) (weight b) (weight c) (weight d) (weight e)
      (weight f) := by simpa only [weight, two_mul_colourIndexEquiv] using h
  refine endScalar_catTrace_proj (P := (colourObj f).property) _
    (tiltingVertex h₁ ≫ weyl k (weight d) (weight_lt d) ◁ tiltingVertex h₂ ≫
      (α_ (weyl k (weight d) (weight_lt d)) (weyl k (weight c) (weight_lt c))
        (weyl k (weight a) (weight_lt a))).inv ≫
      tiltingCovertex h₃ ▷ weyl k (weight a) (weight_lt a) ≫ tiltingCovertex h₄) rfl
    ((catTrace_tetrahedronPos _ _ _ _ _ _ (even_two_mul _) _ _ _ _ _ _ _ _ _ _ _ _).trans
      (congrArg (· • _) ?_))
  rw [closureTrace_tetrahedralNet loop_param_eq (qInt_param_ne_zero (k := k))
    (Nat.le_add_left 2 k) _ _ _ _ _ _ _ _ _ _ _ _ hv]
  simp only [weight, two_mul_colourIndexEquiv]

/-- The negative tetrahedron of vertices is the tetrahedral coefficient. -/
theorem tetrahedronNeg_colourVertex {a b c d e f : Colour (k + 2)}
    (h : IsAdmissibleSextuple (k + 2) a.1 b.1 c.1 d.1 e.1 f.1) :
    tetrahedronNeg ℂ (colourVertex d e c) (colourVertex e f a) (colourCovertex d f b)
        (colourCovertex c b a) =
      tetrahedralCoefficient (param k) a.1 b.1 c.1 d.1 e.1 f.1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isAdmissibleSextuple_iff_faces.1 h
  simp only [tetrahedronNeg, colourVertex, colourCovertex, dif_pos h₁, dif_pos h₂, dif_pos h₃,
    dif_pos h₄]
  have hv : IsAdmissibleSextuple (k + 2) (weight a) (weight b) (weight c) (weight d) (weight e)
      (weight f) := by simpa only [weight, two_mul_colourIndexEquiv] using h
  refine endScalar_catTrace_proj (P := (colourObj f).property) _
    (tiltingVertex h₄ ≫ tiltingVertex h₃ ▷ weyl k (weight a) (weight_lt a) ≫
      (α_ (weyl k (weight d) (weight_lt d)) (weyl k (weight c) (weight_lt c))
        (weyl k (weight a) (weight_lt a))).hom ≫
      weyl k (weight d) (weight_lt d) ◁ tiltingCovertex h₂ ≫ tiltingCovertex h₁) rfl
    ((catTrace_tetrahedronNeg _ _ _ _ _ _ (even_two_mul _) _ _ _ _ _ _ _ _ _ _ _ _).trans
      (congrArg (· • _) ?_))
  rw [closureTrace_tetrahedralNet_reflect loop_param_eq (qInt_param_ne_zero (k := k))
    (Nat.le_add_left 2 k) _ _ _ _ _ _ _ _ _ _ _ _ hv]
  simp only [weight, two_mul_colourIndexEquiv]

/-- The vertices of `PSU(2)_k` form a vertex family. -/
theorem isVertexFamily_colourVertex :
    IsVertexFamily (param k) (colourObj (k := k)) colourVertex colourCovertex :=
  isVertexFamily_colourObj
    (fun _ _ _ h => ⟨homTracePairing_colourVertex h,
      thetaCoefficient_ne_zero (by
        rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val]
        exact isPrimitiveRoot_param_sq) h (Nat.le_add_left 2 k)⟩)
    (fun _ _ _ _ _ _ h => tetrahedronPos_colourVertex h)
    fun _ _ _ _ _ _ h => tetrahedronNeg_colourVertex h

end RobertsDouble

end Canon

end
