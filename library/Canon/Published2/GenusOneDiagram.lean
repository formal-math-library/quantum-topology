/-
The standard pointed Heegaard diagrams of genus one.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.Surface.TorusType

/-!
# Pointed Heegaard diagrams of genus one

On the torus, a circle `α` and a circle `β` that crosses it exactly once form a Heegaard diagram of
the three-sphere.  A circle `α` that is not null-homotopic and an isotopic translate `β` of it form
a Heegaard diagram of `S¹ × S²`.  The translate may be disjoint from `α`; then the diagram is not
admissible.  It becomes admissible when `β` is moved across `α` so that the two circles cross in two
points and bound two bigons without the basepoint.

The torus is the torus of two angles `x` and `y`.

## Main definitions

* `Published2.GenusOneDiagram.sphere`: the diagram of the three-sphere.
* `Published2.GenusOneDiagram.parallel`: the diagram of `S¹ × S²` with disjoint circles.
* `Published2.GenusOneDiagram.bigon`: the diagram of `S¹ × S²` with two crossings.
-/

namespace Published2.GenusOneDiagram

open FloerAnalysis HeegaardFloer

/-- The *pointed Heegaard diagram of genus one of the three-sphere*: on the torus of the angles `x`
and `y` the circle `α` is the meridian on which `y` has the value `b`, and the circle `β` is the
longitude on which `x` has the value `a`.  They cross in exactly one point.  The basepoint is a
point `p` on neither of them.

See more: ozsvath-szabo-holomorphic-disks-three p.14
See more: ozsvath-szabo-holomorphic-disks p.6
Convention: the page has a circle for every lens space, which crosses the first one as often as the order of the fundamental group says; the three-sphere is the case of one crossing.  The two circles are coordinate circles of the torus, as any two that cross once are up to diffeomorphism. -/
noncomputable def sphere (a b : Circle) (p : AngleTorus) (ha : p.1 ≠ a) (hb : p.2 ≠ b) :
    PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := { toIsManifold := inferInstance, toT2Space := inferInstance }
  nonemptySurface := ⟨p⟩
  isOfType := Surface.isOfType_torus
  lower _ u := AngleTorus.mk u b
  upper _ v := AngleTorus.mk a v
  w _ := p
  lower_isSmoothEmbedding := TorusCircles.isSmoothEmbedding_meridianCurve b
  upper_isSmoothEmbedding := TorusCircles.isSmoothEmbedding_longitudeCurve a
  lower_disjoint := Subsingleton.pairwise
  upper_disjoint := Subsingleton.pairwise
  transverse i j s t _ := TorusCircles.velocity_cross b a i j s t
  w_injective := Function.injective_of_subsingleton _
  w_notMem _ h := h.elim (fun h => hb (TorusCircles.mem_meridian.1 h))
    fun h => ha (TorusCircles.mem_longitude.1 h)
  lower_component _ hq := ⟨0, TorusCircles.mem_compl_meridian hb
    fun h => hq (TorusCircles.mem_meridian.2 h), fun _ _ => Subsingleton.elim _ _⟩
  upper_component _ hq := ⟨0, TorusCircles.mem_compl_longitude ha
    fun h => hq (TorusCircles.mem_longitude.2 h), fun _ _ => Subsingleton.elim _ _⟩

/-- The *pointed Heegaard diagram of `S¹ × S²` with parallel circles*: on the torus of the angles
`x` and `y` the circles `α` and `β` are two longitudes, on which `x` has the different values `a`
and `b`.  They are disjoint and divide the torus into two annuli.  The basepoint `p` lies in one of
the annuli, and the other one is a periodic domain, so the diagram is not admissible.

See more: ozsvath-szabo-holomorphic-disks-three p.14
Convention: the page takes any circle that is not null-homotopic and a disjoint translate of it; here they are coordinate circles of the torus, as any two such circles are up to diffeomorphism. -/
noncomputable def parallel (a b : Circle) (p : AngleTorus) (hab : a ≠ b) (ha : p.1 ≠ a)
    (hb : p.1 ≠ b) : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := { toIsManifold := inferInstance, toT2Space := inferInstance }
  nonemptySurface := ⟨p⟩
  isOfType := Surface.isOfType_torus
  lower _ u := AngleTorus.mk a u
  upper _ v := AngleTorus.mk b v
  w _ := p
  lower_isSmoothEmbedding := TorusCircles.isSmoothEmbedding_longitudeCurve a
  upper_isSmoothEmbedding := TorusCircles.isSmoothEmbedding_longitudeCurve b
  lower_disjoint := Subsingleton.pairwise
  upper_disjoint := Subsingleton.pairwise
  transverse _ _ _ _ h := (hab (congrArg Prod.fst h)).elim
  w_injective := Function.injective_of_subsingleton _
  w_notMem _ h := h.elim (fun h => ha (TorusCircles.mem_longitude.1 h))
    fun h => hb (TorusCircles.mem_longitude.1 h)
  lower_component _ hq := ⟨0, TorusCircles.mem_compl_longitude ha
    fun h => hq (TorusCircles.mem_longitude.2 h), fun _ _ => Subsingleton.elim _ _⟩
  upper_component _ hq := ⟨0, TorusCircles.mem_compl_longitude hb
    fun h => hq (TorusCircles.mem_longitude.2 h), fun _ _ => Subsingleton.elim _ _⟩

/-- A point that the isotopy from `x = 0` to `x = sin y` does not cross is off the circle
`x = sin y`. -/
private theorem notMem_upperCurve {p : AngleTorus}
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.1 ≠ Circle.exp (t * (p.2 : ℂ).im)) :
    p ∉ Manifold3.circleSet TorusBigon.upperCurve := fun h => by
  obtain ⟨_, v, rfl⟩ := Manifold3.mem_circleSet.1 h
  exact hp 1 ⟨zero_le_one, le_rfl⟩ (by rw [one_mul]; rfl)

/-- The *pointed Heegaard diagram of `S¹ × S²` with two crossings*: on the torus of the angles `x`
and `y` the circle `α` is the longitude `x = 0`, and the circle `β` is its translate `x = sin y`.
They cross in the two points `(0, 0)` and `(0, π)` and bound the two bigons between `x = 0` and
`x = sin y`.  The basepoint is a point `p` outside of the two bigons, so that the isotopy which
moves `(0, y)` to `(t sin y, y)` takes `α` to `β` without crossing it.

See more: ozsvath-szabo-holomorphic-disks-three p.14
See more: ozsvath-szabo-holomorphic-disks-three p.34
Convention: the pages leave the two curves open up to isotopy off the basepoint; here the Hamiltonian isotopy from `α` to `β` is the one that moves the point `(0, y)` to `(t sin y, y)`. -/
noncomputable def bigon (p : AngleTorus)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.1 ≠ Circle.exp (t * (p.2 : ℂ).im)) : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := { toIsManifold := inferInstance, toT2Space := inferInstance }
  nonemptySurface := ⟨p⟩
  isOfType := Surface.isOfType_torus
  lower _ u := AngleTorus.mk 1 u
  upper _ v := AngleTorus.mk (Circle.exp (v : ℂ).im) v
  w _ := p
  lower_isSmoothEmbedding := TorusBigon.isSmoothEmbedding_lowerCurve
  upper_isSmoothEmbedding := TorusBigon.isSmoothEmbedding_upperCurve
  lower_disjoint := Subsingleton.pairwise
  upper_disjoint := Subsingleton.pairwise
  transverse i j _ _ h := TorusBigon.velocity_cross i j h
  w_injective := Function.injective_of_subsingleton _
  w_notMem _ h := h.elim
    (fun h => hp 0 ⟨le_rfl, zero_le_one⟩ (by simpa using TorusCircles.mem_longitude.1 h))
    fun h => notMem_upperCurve hp h
  lower_component _ hq := ⟨0, TorusCircles.mem_compl_longitude
    (fun h => hp 0 ⟨le_rfl, zero_le_one⟩ (by simpa using h))
    fun h => hq (TorusCircles.mem_longitude.2 h), fun _ _ => Subsingleton.elim _ _⟩
  upper_component _ hq := ⟨0, connectedComponentIn_eq (TorusBigon.basepoint_mem_compl_upper hq) ▸
    connectedComponentIn_eq (TorusBigon.basepoint_mem_compl_upper (notMem_upperCurve hp)) ▸
      mem_connectedComponentIn (notMem_upperCurve hp), fun _ _ => Subsingleton.elim _ _⟩

end Published2.GenusOneDiagram
