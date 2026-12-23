/-
The homotopy equivalence of a Gaussian elimination.
-/
import Canon.Lemmas.FoamCategories.Complexes.Contraction
import Canon.Published.Homology.GaussianElimination

/-!
# The homotopy equivalence of a Gaussian elimination

A Gaussian elimination on a complex `K` in an additive category splits the objects of `K` into
summands `source i`, `target i` and `rest i` and cancels the first two against each other.  The
objects `rest i` with the reduced differential `ν - μ φ⁻¹ λ` form a complex, and this complex is
homotopy equivalent to `K`.

## Main definitions

* `Published.Homology.GaussianElimination.reducedComplex`: the complex that remains.
* `Published.Homology.GaussianElimination.homotopyEquiv`: the homotopy equivalence between `K` and
  the complex that remains.
-/

open CategoryTheory Limits

noncomputable section

namespace Published

namespace Homology

universe v u w

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex V c}

namespace GaussianElimination

variable (S : GaussianElimination K)

/-- The inclusion of the summand `source i`. -/
def inclSource (i : ι) : S.source i ⟶ K.X i := biprod.inl ≫ (S.split i).inv

/-- The inclusion of the summand `target i`. -/
def inclTarget (i : ι) : S.target i ⟶ K.X i := biprod.inl ≫ biprod.inr ≫ (S.split i).inv

/-- The inclusion of the summand `rest i`. -/
def inclRest (i : ι) : S.rest i ⟶ K.X i := biprod.inr ≫ biprod.inr ≫ (S.split i).inv

/-- The projection to the summand `source i`. -/
def projSource (i : ι) : K.X i ⟶ S.source i := (S.split i).hom ≫ biprod.fst

/-- The projection to the summand `target i`. -/
def projTarget (i : ι) : K.X i ⟶ S.target i := (S.split i).hom ≫ biprod.snd ≫ biprod.fst

/-- The projection to the summand `rest i`. -/
def projRest (i : ι) : K.X i ⟶ S.rest i := (S.split i).hom ≫ biprod.snd ≫ biprod.snd

@[reassoc (attr := simp)]
theorem inclSource_projSource (i : ι) : S.inclSource i ≫ S.projSource i = 𝟙 _ := by
  simp [inclSource, projSource]

@[reassoc (attr := simp)]
theorem inclTarget_projSource (i : ι) : S.inclTarget i ≫ S.projSource i = 0 := by
  simp [inclTarget, projSource]

@[reassoc (attr := simp)]
theorem inclRest_projSource (i : ι) : S.inclRest i ≫ S.projSource i = 0 := by
  simp [inclRest, projSource]

@[reassoc (attr := simp)]
theorem inclSource_projTarget (i : ι) : S.inclSource i ≫ S.projTarget i = 0 := by
  simp [inclSource, projTarget]

@[reassoc (attr := simp)]
theorem inclTarget_projTarget (i : ι) : S.inclTarget i ≫ S.projTarget i = 𝟙 _ := by
  simp [inclTarget, projTarget]

@[reassoc (attr := simp)]
theorem inclRest_projTarget (i : ι) : S.inclRest i ≫ S.projTarget i = 0 := by
  simp [inclRest, projTarget]

@[reassoc (attr := simp)]
theorem inclSource_projRest (i : ι) : S.inclSource i ≫ S.projRest i = 0 := by
  simp [inclSource, projRest]

@[reassoc (attr := simp)]
theorem inclTarget_projRest (i : ι) : S.inclTarget i ≫ S.projRest i = 0 := by
  simp [inclTarget, projRest]

@[reassoc (attr := simp)]
theorem inclRest_projRest (i : ι) : S.inclRest i ≫ S.projRest i = 𝟙 _ := by
  simp [inclRest, projRest]

/-- An object of the complex is the biproduct of its three summands. -/
theorem total (i : ι) : S.projSource i ≫ S.inclSource i + S.projTarget i ≫ S.inclTarget i +
    S.projRest i ≫ S.inclRest i = 𝟙 (K.X i) := by
  rw [← cancel_epi (S.split i).inv, ← cancel_mono (S.split i).hom]
  simp only [projSource, inclSource, projTarget, inclTarget, projRest, inclRest]
  ext <;> simp

/-- A morphism out of an object of the complex is determined by what it does on the summands. -/
theorem hom_ext {i : ι} {X : V} {f g : K.X i ⟶ X} (h₁ : S.inclSource i ≫ f = S.inclSource i ≫ g)
    (h₂ : S.inclTarget i ≫ f = S.inclTarget i ≫ g) (h₃ : S.inclRest i ≫ f = S.inclRest i ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← S.total]
  simp only [Preadditive.add_comp, Category.assoc, h₁, h₂, h₃]

/-- The component `φ` of the differential, through the inclusions and projections. -/
theorem phi_eq (i j : ι) : S.phi i j = S.inclSource i ≫ K.d i j ≫ S.projTarget j := by
  simp [phi, inclSource, projTarget]

/-- The component `λ` of the differential, through the inclusions and projections. -/
theorem lam_eq (i j : ι) : S.lam i j = S.inclRest i ≫ K.d i j ≫ S.projTarget j := by
  simp [lam, inclRest, projTarget]

/-- The component `μ` of the differential, through the inclusions and projections. -/
theorem mu_eq (i j : ι) : S.mu i j = S.inclSource i ≫ K.d i j ≫ S.projRest j := by
  simp [mu, inclSource, projRest]

/-- The component `ν` of the differential, through the inclusions and projections. -/
theorem nu_eq (i j : ι) : S.nu i j = S.inclRest i ≫ K.d i j ≫ S.projRest j := by
  simp [nu, inclRest, projRest]

/-- The component from `source i` to `target k` of the square of the differential vanishes. -/
theorem comp_eq_zero (i j k : ι) :
    S.inclSource i ≫ K.d i j ≫ S.projSource j ≫ S.phi j k +
      S.phi i j ≫ S.inclTarget j ≫ K.d j k ≫ S.projTarget k + S.mu i j ≫ S.lam j k = 0 := by
  have h : S.inclSource i ≫ K.d i j ≫ (S.projSource j ≫ S.inclSource j +
      S.projTarget j ≫ S.inclTarget j + S.projRest j ≫ S.inclRest j) ≫ K.d j k ≫
      S.projTarget k = 0 := by
    rw [S.total]
    simp
  simpa [phi_eq, lam_eq, mu_eq] using h

/-- Without a differential from `i` to `j` there is nothing to invert. -/
theorem phiInv_of_not_rel {i j : ι} (h : ¬c.Rel i j) : S.phiInv i j = 0 := by
  rw [phiInv]
  split_ifs with h'
  · have h0 : S.phi i j = 0 := by simp [phi, K.shape _ _ h]
    have h1 : inv (S.phi i j) ≫ S.phi i j = 0 := by simp only [h0, comp_zero]
    rw [← Category.id_comp (inv (S.phi i j)), ← IsIso.inv_hom_id (S.phi i j), h1, zero_comp]
  · rfl

/-- The component `φ` of the differential that leaves `i` is inverted by `φ⁻¹`. -/
@[reassoc]
theorem phi_phiInv (i : ι) : S.phi i (c.next i) ≫ S.phiInv i (c.next i) = 𝟙 _ := by
  by_cases h : c.Rel i (c.next i)
  · have : IsIso (S.phi i (c.next i)) := S.isIso _ _ h
    rw [phiInv, dif_pos this]
    exact IsIso.hom_inv_id _
  · exact (S.isZero_source i fun j hj => h (c.next_eq' hj ▸ hj)).eq_of_src _ _

/-- The component `φ` of the differential that reaches `i` is inverted by `φ⁻¹`. -/
@[reassoc]
theorem phiInv_phi (i : ι) : S.phiInv (c.prev i) i ≫ S.phi (c.prev i) i = 𝟙 _ := by
  by_cases h : c.Rel (c.prev i) i
  · have : IsIso (S.phi (c.prev i) i) := S.isIso _ _ h
    rw [phiInv, dif_pos this]
    exact IsIso.inv_hom_id _
  · exact (S.isZero_target i fun j hj => h (c.prev_eq' hj ▸ hj)).eq_of_src _ _

/-- The summands `rest i` are retracts of the objects of `K`, and `φ⁻¹` contracts what is left. -/
def contraction : FoamCat.PartialContraction K S.rest where
  incl i := S.inclRest i - S.lam i (c.next i) ≫ S.phiInv i (c.next i) ≫ S.inclSource i
  proj i := S.projRest i - S.projTarget i ≫ S.phiInv (c.prev i) i ≫ S.mu (c.prev i) i
  htpy i j := S.projTarget i ≫ S.phiInv j i ≫ S.inclSource j
  htpy_zero i j h := by simp [S.phiInv_of_not_rel h]
  incl_proj i := by simp
  incl_htpy i j := by simp
  htpy_proj i j := by simp
  total i := by
    have h1 : S.phiInv (c.prev i) i ≫ S.inclSource (c.prev i) ≫ K.d (c.prev i) i =
        S.phiInv (c.prev i) i ≫ S.inclSource (c.prev i) ≫ K.d (c.prev i) i ≫ S.projSource i ≫
          S.inclSource i + S.inclTarget i + S.phiInv (c.prev i) i ≫ S.mu (c.prev i) i ≫
          S.inclRest i := by
      have h := S.phiInv (c.prev i) i ≫= S.inclSource (c.prev i) ≫= K.d (c.prev i) i ≫=
        (S.total i).symm
      have h' := S.phiInv_phi i =≫ S.inclTarget i
      simp only [S.phi_eq, Category.assoc, Category.id_comp] at h'
      simpa only [S.mu_eq, Category.comp_id, Category.assoc, Preadditive.comp_add, h'] using h
    have h2 := S.phiInv (c.prev i) i ≫= S.comp_eq_zero (c.prev i) i (c.next i) =≫
      (S.phiInv i (c.next i) ≫ S.inclSource i)
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, S.phi_phiInv_assoc,
      S.phiInv_phi_assoc, Limits.comp_zero, Limits.zero_comp] at h2
    have h3 := S.phi_phiInv i =≫ S.inclSource i
    simp only [S.phi_eq, Category.assoc, Category.id_comp] at h3
    refine S.hom_ext ?_ ?_ ?_
    · simp [dNext, prevD, h3]
    · simp only [dNext, prevD, AddMonoidHom.mk'_apply, Preadditive.comp_add, Preadditive.sub_comp,
        Preadditive.comp_sub, Category.assoc, S.inclTarget_projRest_assoc, zero_comp,
        S.inclTarget_projTarget_assoc, h1, Category.comp_id]
      refine sub_eq_zero.1 (Eq.trans ?_ h2)
      abel
    · simp [dNext, prevD, S.lam_eq]

/-- The inclusion of `rest i`, in terms of the differential that leaves the object `i`. -/
theorem contraction_incl {i j : ι} (h : c.Rel i j) :
    S.contraction.incl i = S.inclRest i - S.lam i j ≫ S.phiInv i j ≫ S.inclSource i := by
  obtain rfl := c.next_eq' h
  rfl

/-- The projection to `rest j`, in terms of the differential that reaches the object `j`. -/
theorem contraction_proj {i j : ι} (h : c.Rel i j) :
    S.contraction.proj j = S.projRest j - S.projTarget j ≫ S.phiInv i j ≫ S.mu i j := by
  obtain rfl := c.prev_eq' h
  rfl

/-- The differential of the contracted complex is the reduced differential. -/
theorem contraction_diff (i j : ι) : S.contraction.diff i j = S.reducedDifferential i j := by
  by_cases h : c.Rel i j
  · have h1 := S.phi_phiInv i
    rw [c.next_eq' h] at h1
    have h2 : S.lam i j ≫ S.phiInv i j ≫ S.phi i j ≫ S.phiInv i j ≫ S.mu i j = S.zigzag i j := by
      rw [reassoc_of% h1, zigzag]
    simp only [S.phi_eq, Category.assoc] at h2
    rw [FoamCat.PartialContraction.diff, S.contraction_incl h, S.contraction_proj h]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, h2]
    simp [reducedDifferential, zigzag, S.nu_eq, S.lam_eq, S.mu_eq]
  · simp [FoamCat.PartialContraction.diff, reducedDifferential, zigzag, S.nu_eq, K.shape _ _ h,
      S.phiInv_of_not_rel h]

/-- The complex that a Gaussian elimination leaves: its objects are the summands `rest i` of the
objects of `K`, and its differential is the reduced differential `ν - μ φ⁻¹ λ`. -/
def reducedComplex : HomologicalComplex V c where
  X := S.rest
  d := S.reducedDifferential
  shape i j h := by
    rw [← S.contraction_diff]
    exact S.contraction.complex.shape i j h
  d_comp_d' i j k hij hjk := by
    rw [← S.contraction_diff, ← S.contraction_diff]
    exact S.contraction.complex.d_comp_d' i j k hij hjk

/-- The **homotopy equivalence of a Gaussian elimination** between the complex `K` and the complex
that remains.  The map from `K` is `0` on `source i`, `-μ φ⁻¹` on `target i` and the identity on
`rest i`; the map to `K` sends `rest i` identically to `rest i` and by `-φ⁻¹ λ` to `source i`.
Here `μ φ⁻¹` belongs to the differential that reaches the object `K.X i` and `φ⁻¹ λ` to the one
that leaves it.

See more: clark-morrison-walker-functoriality p.68 -/
def homotopyEquiv : HomotopyEquiv K S.reducedComplex where
  hom.f i := S.projRest i - S.projTarget i ≫ S.phiInv (c.prev i) i ≫ S.mu (c.prev i) i
  hom.comm' i j h := by
    refine Eq.trans ?_ (S.contraction.projHom.comm' i j h)
    exact congrArg _ (S.contraction_diff i j).symm
  inv.f i := S.inclRest i - S.lam i (c.next i) ≫ S.phiInv i (c.next i) ≫ S.inclSource i
  inv.comm' i j h := by
    refine (S.contraction.inclHom.comm' i j h).trans ?_
    exact congrArg (· ≫ _) (S.contraction_diff i j)
  homotopyHomInvId :=
    { hom := fun i j => -(S.projTarget i ≫ S.phiInv j i ≫ S.inclSource j)
      zero := fun i j h => by simp [S.phiInv_of_not_rel h]
      comm := S.contraction.homotopyEquiv.homotopyHomInvId.comm }
  homotopyInvHomId := Homotopy.ofEq (by ext i; exact S.contraction.incl_proj i)

end GaussianElimination

end Homology

end Published
