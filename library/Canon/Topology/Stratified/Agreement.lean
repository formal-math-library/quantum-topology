import Canon.Geometry.Manifold.GenericMap.Chambering
import Canon.AlgebraicTopology.IntersectionHomology.Basic
import Canon.Topology.Stratified.ThomMather

open Set

noncomputable section

universe u

namespace PointedOpenCone

variable {X : Type u} [TopologicalSpace X]

/-- The map `CX → c°(X)`: the apex goes to the cone point `[(x₀, 0)]`, `[(x, t)]` to `[(x, t)]`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Example 1.40 (p. 69).
Catalogue: qt-con-open-cone. -/
def toOpenCone (x₀ : X) : PointedOpenCone X → OpenCone X :=
  Quotient.lift (Sum.elim (fun _ => Quotient.mk _ (x₀, ⟨0, le_rfl, zero_lt_one⟩))
    (Quotient.mk _)) fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
        · rfl
        · exact Quotient.sound (Or.inr ⟨rfl, hb⟩)
        · exact Quotient.sound (Or.inr ⟨ha, rfl⟩)
        · exact Quotient.sound (Or.inr ⟨ha, hb⟩)

/-- For nonempty `X`, the pointed open cone `CX` is homeomorphic to the open cone `c°(X)`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Example 1.40 (p. 69).
Catalogue: qt-con-open-cone. -/
def homeomorphOpenCone [Nonempty X] : PointedOpenCone X ≃ₜ OpenCone X where
  toFun := toOpenCone (Classical.arbitrary X)
  invFun := Quotient.lift (fun p => Quotient.mk _ (Sum.inr p)) fun _ _ h =>
    Quotient.sound (h.elim (fun h => Or.inl (congrArg Sum.inr h)) Or.inr)
  left_inv c := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    rcases a with ⟨⟩ | p
    · exact Quotient.sound (Or.inr ⟨rfl, trivial⟩)
    · rfl
  right_inv c := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep c
    rfl
  continuous_toFun := (continuous_const.sumElim continuous_quotient_mk').quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp continuous_inr).quotient_lift _

/-- The homeomorphism `CX ≃ₜ c°(X)` sends the apex to the cone point `[(x, 0)]` (any `x`).
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Example 1.40 (p. 69).
Catalogue: qt-con-open-cone. -/
theorem homeomorphOpenCone_apex [Nonempty X] (x : X) :
    homeomorphOpenCone (apex : PointedOpenCone X) = Quotient.mk _ (x, ⟨0, le_rfl, zero_lt_one⟩) :=
  Quotient.sound (Or.inr ⟨rfl, rfl⟩)

/-- The homeomorphism `CX ≃ₜ c°(X)` carries each skeleton of `CX` onto that of `c°(X)`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Example 1.40 (p. 69).
Catalogue: qt-con-open-cone. -/
theorem image_skeleton_homeomorphOpenCone [Nonempty X] (s : ℕ → Set X) (j : ℕ) :
    homeomorphOpenCone '' skeleton s j = OpenCone.skeleton s j := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rcases a with ⟨⟩ | p
    · exact ⟨(Classical.arbitrary X, ⟨0, le_rfl, zero_lt_one⟩), Or.inl rfl, rfl⟩
    · exact ⟨p, ha, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Quotient.mk _ (Sum.inr p), ⟨Sum.inr p, hp, rfl⟩, rfl⟩

/-- Where the two cones differ: `c°(∅)` is empty, while `C(∅)` is a point.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), Example 1.40 (p. 69).
Catalogue: qt-con-open-cone. -/
theorem isEmpty_openCone_empty : IsEmpty (OpenCone Empty) :=
  ⟨fun c => Quotient.inductionOn c fun p => p.1.elim⟩

end PointedOpenCone

namespace ThomMather.OpenCone

/-- The relation of the open cone `c_0(Y)` is that of `PointedOpenCone Y`: two points of
`pt ⊔ Y × [0, 1)` are identified exactly when they are equal or both lie in `pt ⊔ Y × {0}`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
theorem ker_collapse_eq (Y : Type u) :
    Setoid.ker (collapse Y) = PointedOpenCone.setoid Y := by
  ext a b
  rw [Setoid.ker_def]
  change _ ↔ a = b ∨ _
  rcases a with ⟨⟩ | ⟨y, t⟩ <;> rcases b with ⟨⟩ | ⟨y', t'⟩
  · simp [collapse]
  · by_cases ht' : (t' : ℝ) = 0 <;> simp [collapse]
  · by_cases ht : (t : ℝ) = 0 <;> simp [collapse]
  · by_cases ht : t = 0 <;> by_cases ht' : t' = 0 <;> simp [collapse, ht, ht']
    exact fun _ h => ht' h.symm

/-- The open cone `c_0(Y)` is homeomorphic to `PointedOpenCone Y` for every `Y`, including
`Y = ∅`, by the identity on `pt ⊔ Y × [0, 1)`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
def homeomorphPointedOpenCone (Y : Type u) [TopologicalSpace Y] :
    ThomMather.OpenCone Y ≃ₜ PointedOpenCone Y where
  toFun := Quotient.lift (fun a => (Quotient.mk _ a : PointedOpenCone Y)) fun _ _ h =>
    Quotient.sound (by rw [← ker_collapse_eq]; exact h)
  invFun := Quotient.lift (fun a => (Quotient.mk _ a : ThomMather.OpenCone Y)) fun _ _ h =>
    Quotient.sound (by rw [ker_collapse_eq]; exact h)
  left_inv c := Quotient.inductionOn c fun _ => rfl
  right_inv c := Quotient.inductionOn c fun _ => rfl
  continuous_toFun := continuous_quotient_mk'.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.quotient_lift _

/-- The homeomorphism `c_0(Y) ≃ₜ PointedOpenCone Y` sends the cone point to the apex.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
theorem homeomorphPointedOpenCone_apex (Y : Type u) [TopologicalSpace Y] :
    homeomorphPointedOpenCone Y apex = PointedOpenCone.apex :=
  rfl

/-- The homeomorphism `c_0(Y) ≃ₜ PointedOpenCone Y` sends `[(y, t)]` to the class of `(y, t)`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
theorem homeomorphPointedOpenCone_mk {Y : Type u} [TopologicalSpace Y] (y : Y)
    (t : Ico (0 : ℝ) 1) :
    homeomorphPointedOpenCone Y (mk y t) = Quotient.mk _ (Sum.inr (y, t)) :=
  rfl

end ThomMather.OpenCone


end
