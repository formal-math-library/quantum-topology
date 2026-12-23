import Canon.TangleGeneral.Generation.Proofs.Classes.Jets
import Canon.TangleGeneral.Generation.Proofs.Classes.Marked
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# The filtration of marked curves by their horizontal points

The marked curves without horizontal points, those whose horizontal points are minima, those that
may also have maxima with a mark that does not vanish on the tangent, and those that may also
have births, are nested subdiagrams of the marked curves.

## Main definitions

* `TangleGeneral.Generation.regularCurves`, `minimaCurves`, `maximaCurves`, `framedCurves`.
-/

open CategoryTheory Opposite Simplicial HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk kk' : Fin (k + 1) → ℕ}

/-- A condition on the horizontal points of marked families, with their marks. -/
abbrev PointCondition (k : ℕ) : Type :=
  ∀ {l : ℕ}, Set (Total 0 (k + 1) l) → Total 0 (k + 1) l → (Fin (k + 1) → ℝ) → Prop

/-- Every horizontal point of the family satisfies the condition. -/
def MarkedSimplex.HasPoints (σ : MarkedSimplex kk l) (P : PointCondition k) : Prop :=
  ∀ x, ∀ hx : x ∈ σ.M, IsHorizontal σ.M x → P σ.M x (σ.markAt hx)

/-- A condition which depends only on the member near the point. -/
structure IsLocalCondition (P : PointCondition k) : Prop where
  /-- It is kept by pulling back. -/
  preimage : ∀ {l m : ℕ} {kk : Fin (k + 1) → ℕ} (σ : PBordSimplex 0 1 (k + 1) kk l)
    (f : Fin (m + 1) → Fin (l + 1)) (x : Total 0 (k + 1) m) (w : Fin (k + 1) → ℝ),
    Total.map f x ∈ σ.M → P σ.M (Total.map f x) w → P (Total.map f ⁻¹' σ.M) x w
  /-- It is kept in smaller boxes. -/
  inter : ∀ {l : ℕ} {kk' : Fin (k + 1) → ℕ} (M : Set (Total 0 (k + 1) l))
    (I : ∀ i, IntSimplex (kk' i) l) (x : Total 0 (k + 1) l) (w : Fin (k + 1) → ℝ),
    x.2 ∈ boxFamily I → P M x w → P (M ∩ Prod.snd ⁻¹' boxFamily I) x w

/-- Pulling back keeps a local condition at the horizontal points. -/
theorem MarkedSimplex.HasPoints.spatial {σ : MarkedSimplex kk l} {P : PointCondition k}
    (h : σ.HasPoints P) (hP : IsLocalCondition P) (f : Fin (m + 1) → Fin (l + 1)) :
    (σ.spatial f).HasPoints P := fun x hx hh ↦
  hP.preimage σ.toPBordSimplex f x _ hx
    (h _ hx ((isHorizontal_preimage_iff σ.toPBordSimplex f hx).1 hh))

/-- Smaller boxes keep a local condition at the horizontal points. -/
theorem MarkedSimplex.HasPoints.reindex {σ : MarkedSimplex kk l} {P : PointCondition k}
    (h : σ.HasPoints P) (hP : IsLocalCondition P)
    (g : ∀ i : Fin (k + 1), Fin (kk' i + 1) →o Fin (kk i + 1)) :
    (σ.reindex g).HasPoints P := fun x hx hh ↦
  hP.inter σ.M _ x _ hx.2 (h x hx.1 ((isHorizontal_inter_iff _ hx.2).1 hh))

/-- The marked families all of whose horizontal points satisfy a local condition. -/
def pointsSub (P : PointCondition k) (hP : IsLocalCondition P) : Sub (Marked k) :=
  Sub.ofMem (fun σ ↦ MarkedSimplex.HasPoints σ P) (fun f _ h ↦ h.spatial hP f.unop.toOrderHom)
    fun a _ _ h ↦ h.reindex hP fun i ↦ (a.unop i).toOrderHom

/-- Conditions that hold more often give larger subdiagrams. -/
theorem pointsSub_mono {P Q : PointCondition k} (hP : IsLocalCondition P) (hQ : IsLocalCondition Q)
    (h : ∀ {l : ℕ} (M : Set (Total 0 (k + 1) l)) x w, P M x w → Q M x w) :
    pointsSub P hP ≤ pointsSub Q hQ :=
  fun _ _ _ hz x hx hh ↦ h _ x _ (hz x hx hh)

/-- The condition that no point is horizontal. -/
abbrev noPoint : PointCondition k := fun _ _ _ ↦ False

/-- The condition of the minima. -/
abbrev minimumPoint : PointCondition k := fun M x _ ↦ IsMinimum M x

/-- The condition of the minima and the marked maxima. -/
abbrev extremumPoint : PointCondition k := fun M x w ↦ IsMinimum M x ∨ IsMaximum M x w

/-- The condition of the extrema and the marked births. -/
abbrev framedPoint : PointCondition k :=
  fun M x w ↦ IsMinimum M x ∨ IsMaximum M x w ∨ IsBirth M x w

/-- Minima are kept by pulling back. -/
theorem IsMinimum.preimage (σ : PBordSimplex 0 1 (k + 1) kk l) (f : Fin (m + 1) → Fin (l + 1))
    {x : Total 0 (k + 1) m} (hx : Total.map f x ∈ σ.M) (h : IsMinimum σ.M (Total.map f x)) :
    IsMinimum (Total.map f ⁻¹' σ.M) x :=
  ⟨(isHorizontal_preimage_iff σ f hx).2 h.1,
    h.2.imp fun _ hc ↦ ⟨(isCurveAt_preimage_iff f x).2 hc.1, hc.2⟩⟩

/-- Marked maxima are kept by pulling back. -/
theorem IsMaximum.preimage (σ : PBordSimplex 0 1 (k + 1) kk l) (f : Fin (m + 1) → Fin (l + 1))
    {x : Total 0 (k + 1) m} {w : Fin (k + 1) → ℝ} (hx : Total.map f x ∈ σ.M)
    (h : IsMaximum σ.M (Total.map f x) w) : IsMaximum (Total.map f ⁻¹' σ.M) x w :=
  ⟨(isHorizontal_preimage_iff σ f hx).2 h.1,
    h.2.imp fun _ hc ↦ ⟨(isCurveAt_preimage_iff f x).2 hc.1, hc.2⟩⟩

/-- Marked births are kept by pulling back. -/
theorem IsBirth.preimage (σ : PBordSimplex 0 1 (k + 1) kk l) (f : Fin (m + 1) → Fin (l + 1))
    {x : Total 0 (k + 1) m} {w : Fin (k + 1) → ℝ} (hx : Total.map f x ∈ σ.M)
    (h : IsBirth σ.M (Total.map f x) w) : IsBirth (Total.map f ⁻¹' σ.M) x w :=
  ⟨(isHorizontal_preimage_iff σ f hx).2 h.1,
    h.2.imp fun _ hc ↦ ⟨(isCurveAt_preimage_iff f x).2 hc.1, hc.2⟩⟩

variable {M : Set (Total 0 (k + 1) l)} {x : Total 0 (k + 1) l} {w : Fin (k + 1) → ℝ}
  {I : ∀ i, IntSimplex (kk' i) l}

/-- Minima are kept in smaller boxes. -/
theorem IsMinimum.inter (hx : x.2 ∈ boxFamily I) (h : IsMinimum M x) :
    IsMinimum (M ∩ Prod.snd ⁻¹' boxFamily I) x :=
  ⟨(isHorizontal_inter_iff I hx).2 h.1,
    h.2.imp fun _ hc ↦ ⟨(isCurveAt_inter_iff I hx).2 hc.1, hc.2⟩⟩

/-- Marked maxima are kept in smaller boxes. -/
theorem IsMaximum.inter (hx : x.2 ∈ boxFamily I) (h : IsMaximum M x w) :
    IsMaximum (M ∩ Prod.snd ⁻¹' boxFamily I) x w :=
  ⟨(isHorizontal_inter_iff I hx).2 h.1,
    h.2.imp fun _ hc ↦ ⟨(isCurveAt_inter_iff I hx).2 hc.1, hc.2⟩⟩

/-- Marked births are kept in smaller boxes. -/
theorem IsBirth.inter (hx : x.2 ∈ boxFamily I) (h : IsBirth M x w) :
    IsBirth (M ∩ Prod.snd ⁻¹' boxFamily I) x w :=
  ⟨(isHorizontal_inter_iff I hx).2 h.1,
    h.2.imp fun _ hc ↦ ⟨(isCurveAt_inter_iff I hx).2 hc.1, hc.2⟩⟩

/-- The condition that no point is horizontal is local. -/
theorem isLocalCondition_noPoint : IsLocalCondition (noPoint (k := k)) :=
  ⟨fun _ _ _ _ _ h ↦ h, fun _ _ _ _ _ h ↦ h⟩

/-- The condition of the minima is local. -/
theorem isLocalCondition_minimumPoint : IsLocalCondition (minimumPoint (k := k)) :=
  ⟨fun σ f _ _ hx h ↦ h.preimage σ f hx, fun _ _ _ _ hx h ↦ h.inter hx⟩

/-- The condition of the extrema is local. -/
theorem isLocalCondition_extremumPoint : IsLocalCondition (extremumPoint (k := k)) :=
  ⟨fun σ f _ _ hx h ↦ h.imp (fun h ↦ h.preimage σ f hx) fun h ↦ h.preimage σ f hx,
    fun _ _ _ _ hx h ↦ h.imp (fun h ↦ h.inter hx) fun h ↦ h.inter hx⟩

/-- The condition of the framed functions is local. -/
theorem isLocalCondition_framedPoint : IsLocalCondition (framedPoint (k := k)) :=
  ⟨fun σ f _ _ hx h ↦ h.imp (fun h ↦ h.preimage σ f hx)
      (Or.imp (fun h ↦ h.preimage σ f hx) fun h ↦ h.preimage σ f hx),
    fun _ _ _ _ hx h ↦ h.imp (fun h ↦ h.inter hx) (Or.imp (fun h ↦ h.inter hx)
      fun h ↦ h.inter hx)⟩

/-- The marked curves without horizontal points. -/
def regularCurves (k : ℕ) : Sub (Marked k) :=
  pointsSub noPoint isLocalCondition_noPoint

/-- The marked curves whose horizontal points are minima. -/
def minimaCurves (k : ℕ) : Sub (Marked k) :=
  pointsSub minimumPoint isLocalCondition_minimumPoint

/-- The marked curves whose horizontal points are minima and marked maxima. -/
def maximaCurves (k : ℕ) : Sub (Marked k) :=
  pointsSub extremumPoint isLocalCondition_extremumPoint

/-- The marked curves whose heights are framed functions. -/
def framedCurves (k : ℕ) : Sub (Marked k) :=
  pointsSub framedPoint isLocalCondition_framedPoint

/-- Regular curves have only minima. -/
theorem regularCurves_le_minimaCurves (k : ℕ) : regularCurves k ≤ minimaCurves k :=
  pointsSub_mono _ _ fun _ _ _ h ↦ h.elim

/-- Curves with only minima have only extrema. -/
theorem minimaCurves_le_maximaCurves (k : ℕ) : minimaCurves k ≤ maximaCurves k :=
  pointsSub_mono _ _ fun _ _ _ h ↦ Or.inl h

/-- Curves with only extrema have framed heights. -/
theorem maximaCurves_le_framedCurves (k : ℕ) : maximaCurves k ≤ framedCurves k :=
  pointsSub_mono _ _ fun _ _ _ h ↦ h.imp_right Or.inl

end TangleGeneral.Generation
