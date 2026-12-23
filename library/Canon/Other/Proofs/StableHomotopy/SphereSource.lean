import Canon.Other.Proofs.StableHomotopy.MadsenTillmann

/-!
# The source of the universal family of spheres

Let `H` be a group over `O(ι)` that is transitive on unit vectors and `N` the stabiliser in `H` of
a coordinate, so that `H / N` is the unit sphere. The classifying space of `H` is modelled by the
orbits of `H` in `EK × frames`, and the source of the family of spheres is the spectrum whose
levels are the Thom spaces of the trivial bundles `ℝ^ι ⊕ ℝ^q` over these orbits.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology
open scoped unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

namespace Frame

/-- Raising a frame commutes with the action of the orthogonal group. -/
theorem raise_smul (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) :
    (A • f).raise = A • f.raise := by
  refine Subtype.ext (funext fun j => ?_)
  ext (k | k)
  · simp [raise, smul_coe]
  · induction k using Fin.cases <;> simp [raise, smul_coe]

end Frame

omit [Fintype ι] [DecidableEq ι] in
/-- In the chart of the interval the suspension adds a first auxiliary coordinate. -/
theorem suspendVector_chart (x : ℝ) (v : Ambient ι q) :
    suspendVector q (intervalChart x, (v : OnePoint (Ambient ι q))) =
      ((splitFirst q).symm (x, v) : OnePoint (Ambient ι (q + 1))) := by
  have h : suspensionChart q ((splitFirst q).symm (x, v)) =
      (intervalChart x, (v : OnePoint _)) := by
    simp [suspensionChart]
  rw [suspendVector, collapseMap, ← h, (isOpenEmbedding_suspensionChart q).injective.extend_apply]

namespace ThomDatum

variable (D : ThomDatum ι)

/-- A frame, a point of `EK`, and any vector of the ambient space or the point at infinity. -/
abbrev SpherePoint (q : ℕ) := UniversalSpace D.K × Frame ι q × OnePoint (Ambient ι q)

/-- Translation of a point by an element of the group, on `EK` and on the frame. -/
def smulSpherePoint (g : D.K) (a : D.SpherePoint q) : D.SpherePoint q :=
  (g • a.1, D.ρ g • a.2.1, a.2.2)

theorem smulSpherePoint_one (a : D.SpherePoint q) : D.smulSpherePoint 1 a = a := by
  simp [smulSpherePoint]

theorem smulSpherePoint_mul (g h : D.K) (a : D.SpherePoint q) :
    D.smulSpherePoint (g * h) a = D.smulSpherePoint g (D.smulSpherePoint h a) := by
  simp [smulSpherePoint, mul_smul]

/-- The suspension of a point. -/
def suspendSpherePoint (p : I × D.SpherePoint q) : D.SpherePoint (q + 1) :=
  (p.2.1, p.2.2.1.raise, suspendVector q (p.1, p.2.2.2))

/-- Suspension commutes with translation. -/
theorem suspendSpherePoint_smul (g : D.K) (t : I) (a : D.SpherePoint q) :
    D.suspendSpherePoint (t, D.smulSpherePoint g a) =
      D.smulSpherePoint g (D.suspendSpherePoint (t, a)) :=
  Prod.ext rfl (Prod.ext (Frame.raise_smul _ _) rfl)

/-- A subgroup over `O(ι)` with transitive action on the unit vectors by its `m`th rows, whose
stabiliser of the coordinate `m` is `N`: the situation of the universal family of spheres, where
the group is `H_{n+1}` and `N` is `H_n`.


-/
structure SphereFibration where
  /-- The coordinate `m`. -/
  last : ι
  /-- The group whose classifying space is the base of the family. -/
  group : Subgroup D.K
  isClosed_group : IsClosed (group : Set D.K)
  mem_N : ∀ g, g ∈ D.N ↔ g ∈ group ∧ ∀ j, (D.ρ g).1 last j = if last = j then 1 else 0
  exists_row : ∀ u : ι → ℝ, ∑ j, u j ^ 2 = 1 → ∃ h ∈ group, ∀ j, (D.ρ h).1 last j = u j

namespace SphereFibration

variable {D} (S : D.SphereFibration)

/-- An orthogonal matrix with a coordinate vector as a row has it as that column as well. -/
theorem column_of_row {A : Matrix.orthogonalGroup ι ℝ} {m : ι}
    (h : ∀ j, A.1 m j = if m = j then 1 else 0) (j : ι) :
    A.1 j m = if m = j then 1 else 0 := by
  have e := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff ι ℝ).1 A.2) j) m
  simpa [Matrix.mul_apply, h, Matrix.one_apply, eq_comm] using e

/-- Points with infinite vector are identified, as are points in one orbit of the group. -/
def sphereSetoid (q : ℕ) : Setoid (D.SpherePoint q) where
  r a b := a.2.2 = ∞ ∧ b.2.2 = ∞ ∨ ∃ h ∈ S.group, D.smulSpherePoint h a = b
  iseqv :=
    { refl := fun a => Or.inr ⟨1, one_mem _, D.smulSpherePoint_one a⟩
      symm := by
        rintro a b (h | ⟨g, hg, rfl⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨g⁻¹, inv_mem hg,
            by rw [← D.smulSpherePoint_mul, inv_mul_cancel, D.smulSpherePoint_one]⟩
      trans := by
        rintro a b c (⟨ha, hb⟩ | ⟨g, hg, rfl⟩) (⟨hb', hc⟩ | ⟨h, hh, rfl⟩)
        · exact Or.inl ⟨ha, hc⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inl ⟨hb', hc⟩
        · exact Or.inr ⟨h * g, mul_mem hh hg, D.smulSpherePoint_mul h g a⟩ }

/-- The levels of the source of the family of spheres: in level `q + 1` the Thom space of the
trivial bundle `ℝ^ι ⊕ ℝ^q` over the orbits of the group in `EK × frames`; level `0` is a
point. -/
def SphereSpace : ℕ → TopCat.{0}
  | 0 => TopCat.of PUnit
  | q + 1 => TopCat.of (Quotient (S.sphereSetoid q))

/-- The base points of the source of the family of spheres. -/
def sphereBase : ∀ n, S.SphereSpace n
  | 0 => PUnit.unit
  | q + 1 =>
    (Quotient.mk _ (UniversalSpace.point, Frame.standard ι q, ∞) : Quotient (S.sphereSetoid q))

/-- The suspension of a class. -/
def suspendSphereClass (p : I × Quotient (S.sphereSetoid q)) : Quotient (S.sphereSetoid (q + 1)) :=
  Quotient.lift (fun a => Quotient.mk _ (D.suspendSpherePoint (p.1, a))) (fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
    · exact Quotient.sound (Or.inl ⟨suspendVector_collapse q _ _ (.inr (.inr ha)),
        suspendVector_collapse q _ _ (.inr (.inr hb))⟩)
    · exact Quotient.sound (Or.inr ⟨g, hg, (D.suspendSpherePoint_smul g p.1 a).symm⟩)) p.2

theorem continuous_suspendSphereClass : Continuous (S.suspendSphereClass (q := q)) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := S.suspendSphereClass)
    (continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
      ((Frame.continuous_raise.comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        ((continuous_collapseMap (isOpenEmbedding_suspensionChart q)).comp
          (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))

/-- The structure maps of the source of the family of spheres. -/
def sphereStructure : ∀ n, C(I × S.SphereSpace n, S.SphereSpace (n + 1))
  | 0 => ContinuousMap.const _ (S.sphereBase 1)
  | _ + 1 => ⟨S.suspendSphereClass, S.continuous_suspendSphereClass⟩

/-- The source of the family of spheres, a model of `Σᵏ⁻¹ (BH)₊` for the group `H` and `k`
coordinates: in level `q + 1` the Thom space of the trivial bundle `ℝ^ι ⊕ ℝ^q` over the
approximation `(EK × frames in ℝ^ι ⊕ ℝ^q) / H` to the classifying space of `H`.


-/
def sphereSource : Spectrum where
  space := S.SphereSpace
  base := S.sphereBase
  structureMap := S.sphereStructure
  structureMap_collapse n t := by
    rcases n with _ | q
    · intro _ _; rfl
    · intro x
      induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
      | _ a =>
        intro h
        refine Quotient.sound (Or.inl ⟨suspendVector_collapse q _ _ ?_, rfl⟩)
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases Quotient.exact h with ⟨h', -⟩ | ⟨g, -, h'⟩
          · exact Or.inr (Or.inr h')
          · exact Or.inr (Or.inr (congrArg (fun b : D.SpherePoint q => b.2.2) h'))

end SphereFibration

end ThomDatum

end StableHomotopy

end Canon

end
