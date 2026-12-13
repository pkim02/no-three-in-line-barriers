/-
  A full-square obstruction to reconfiguration.
  Tested with Lean 4.36.0 and its standard library. No external libraries.
  A board is represented by a list of distinct points in arbitrary order.
-/
import Std
namespace NoThree
abbrev Pt := Nat × Nat
abbrev Board := List Pt
abbrev Edge := Pt × Pt

def Inside (n : Nat) (p : Pt) : Prop := p.1 < n ∧ p.2 < n

-- Expansion of the zero determinant, with both sides nonnegative.
def OnLine (p a b : Pt) : Prop :=
  p.1 * a.2 + a.1 * b.2 + b.1 * p.2 = p.2 * a.1 + a.2 * b.1 + b.2 * p.1

instance (n : Nat) (p : Pt) : Decidable (Inside n p) := by unfold Inside; infer_instance
instance (p a b : Pt) : Decidable (OnLine p a b) := by unfold OnLine; infer_instance

def Safe (n : Nat) (s : Board) : Prop :=
  s.Nodup ∧ (∀ a ∈ s, Inside n a) ∧
    ∀ p ∈ s, ∀ a ∈ s, ∀ b ∈ s, p ≠ a → p ≠ b → a ≠ b → ¬ OnLine p a b

instance (n : Nat) (s : Board) : Decidable (Safe n s) := by unfold Safe; infer_instance

-- These are weaker step conditions than single-point updates.
-- The proof allows *any* deletion or insertion without mixing the two.
-- In particular lists may be reordered.
inductive Path (n floor : Nat) (start : Board) : Board → Prop
  | initial : Safe n start → floor ≤ start.length → Path n floor start start
  | move {u v} : Path n floor start u → Safe n v → floor ≤ v.length →
      (u ⊆ v ∨ v ⊆ u) → Path n floor start v

def ends (ls : List Edge) : Board := ls.flatMap fun e => [e.1, e.2]

def gate (p : Pt) (s : Board) : List Edge :=
  s.flatMap fun a =>
    ((s.filter fun b => decide ((a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) ∧
                                 OnLine p a b))).map fun b => (a,b)

def Strong (n r : Nat) (s : Board) : Prop :=
  ∀ x ∈ List.range n, ∀ y ∈ List.range n,
    (x,y) ∈ s ∨ (r ≤ (gate (x,y) s).length ∧ (ends (gate (x,y) s)).Nodup)
instance (n r : Nat) (s : Board) : Decidable (Strong n r s) := by
  unfold Strong; infer_instance

theorem inGate {p : Pt} {s : Board} {e : Edge} (h : e ∈ gate p s) :
    e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2 ∧ OnLine p e.1 e.2 := by
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hb, hq⟩ := List.mem_filter.mp hb
  obtain ⟨hab, line⟩ := of_decide_eq_true hq
  refine ⟨ha, hb, ?_, line⟩
  change a ≠ b
  intro h
  subst b
  simp at hab

def absent (s : Board) (e : Edge) : Pt := if e.1 ∈ s then e.2 else e.1

theorem absent_sublist (u : Board) (ls : List Edge) :
    (ls.map (absent u)).Sublist (ends ls) := by
  induction ls with
  | nil => exact List.Sublist.slnil
  | cons e ls ih =>
    change (absent u e :: ls.map (absent u)).Sublist (e.1 :: e.2 :: ends ls)
    unfold absent
    split
    · exact (ih.cons_cons e.2).cons e.1
    · exact (ih.cons e.2).cons_cons e.1

theorem budget {u v s : Board} {n : Nat} {p : Pt}
    (hu : Safe n u) (hv : Safe n v) (huv : u ⊆ v) (hus : u ⊆ s)
    (hp : p ∈ v) (out : p ∉ s) (nodup : (ends (gate p s)).Nodup) :
    (gate p s).length + u.length ≤ s.length := by
  have h : ∀ q ∈ (gate p s).map (absent u), q ∈ s ∧ q ∉ u := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,b,ne,line⟩ := inGate he
    have na : p ≠ e.1 := fun h => out (h.symm ▸ a)
    have nb : p ≠ e.2 := fun h => out (h.symm ▸ b)
    unfold absent
    split
    · rename_i ha
      exact ⟨b, fun hb => hv.2.2 p hp _ (huv ha) _ (huv hb) na nb ne line⟩
    · rename_i ha
      exact ⟨a,ha⟩
  have d : ((gate p s).map (absent u) ++ u).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(absent_sublist u _).nodup nodup, hu.1, ?_⟩
    intro a ha b hb hEq
    exact (h a ha).2 (hEq.symm ▸ hb)
  have sub : (gate p s).map (absent u) ++ u ⊆ s := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (h a ha).1
    · exact hus ha
  simpa only [List.length_append, List.length_map] using d.length_le_of_subset sub

theorem cap_path {n r floor : Nat} {s t : Board}
    (witness : Strong n r s) (cut : s.length < r + floor)
    (path : Path n floor s t) : t ⊆ s ∧ Safe n t ∧ floor ≤ t.length := by
  induction path with
  | initial hs hsize => exact ⟨fun _ h => h, hs, hsize⟩
  | @move u v _ hv hsize change ih =>
    obtain ⟨hus,hu,large⟩ := ih
    refine ⟨?_,hv,hsize⟩
    rcases change with h|h
    · intro p hp
      have inside := hv.2.1 p hp
      obtain hpS|⟨num,nodup⟩ :=
        witness p.1 (List.mem_range.mpr inside.1) p.2 (List.mem_range.mpr inside.2)
      · exact hpS
      · by_cases old : p ∈ s
        · exact old
        · have bound := budget hu hv h hus hp old nodup
          exact False.elim ((Nat.not_le_of_gt cut) (Nat.le_trans (Nat.add_le_add num large) bound))
    · exact List.Subset.trans h hus

theorem cannot_grow {n r floor : Nat} {s t : Board}
    (witness : Strong n r s) (cut : s.length < r + floor) (path : Path n floor s t) :
    t.length ≤ s.length := by
  obtain ⟨sub,safe,_⟩ := cap_path witness cut path
  exact safe.1.length_le_of_subset sub

end NoThree

namespace NoThree.Example75

def start : Board := [
  (0,28),(0,41),(1,43),(1,55),(2,16),(2,51),(3,32),(3,36),(4,35),
  (4,57),(5,15),(5,20),(6,22),(6,43),(7,60),(7,64),(8,46),(8,49),
  (9,10),(9,36),(10,7),(10,65),(11,19),(11,23),(12,18),(12,40),(13,45),
  (13,47),(14,7),(14,53),(15,58),(15,69),(16,15),(16,72),(17,4),(17,39),
  (18,26),(18,62),(19,1),(19,63),(20,44),(20,69),(21,14),(22,47),(22,68),
  (23,2),(23,63),(24,45),(25,8),(25,34),(26,56),(27,13),(27,22),(28,8),
  (28,74),(29,13),(29,24),(30,20),(30,32),(31,1),(31,6),(32,44),(32,71),
  (33,0),(33,37),(34,12),(34,49),(35,17),(35,70),(36,65),(36,71),(37,33),
  (37,41),(38,3),(38,9),(39,4),(39,57),(40,25),(40,62),(41,37),(41,74),
  (42,3),(42,30),(43,68),(43,73),(44,42),(44,54),(45,50),(45,61),(46,0),
  (46,66),(47,52),(47,61),(48,18),(49,40),(49,66),(50,29),(51,11),(51,72),
  (52,6),(52,27),(53,60),(54,5),(54,30),(55,11),(55,73),(56,12),(56,48),
  (57,35),(57,70),(58,2),(58,59),(59,5),(59,16),(60,21),(60,67),(61,27),
  (61,29),(62,34),(62,56),(63,51),(63,55),(64,9),(64,67),(65,38),(65,64),
  (66,25),(66,28),(67,10),(67,14),(68,31),(68,52),(69,54),(69,59),(70,17),
  (70,39),(71,38),(71,42),(72,23),(72,58),(73,19),(73,31),(74,33),(74,46)]

def larger : Board := [
  (0,13),(0,32),(1,44),(1,52),(2,30),(2,39),(3,60),(3,64),(4,24),
  (4,36),(5,43),(5,62),(6,56),(6,65),(7,48),(7,54),(8,18),(8,23),
  (9,6),(9,36),(10,3),(10,29),(11,42),(11,47),(12,5),(12,27),(13,17),
  (13,74),(14,3),(14,59),(15,14),(15,21),(16,24),(16,49),(17,53),(17,61),
  (18,6),(18,66),(19,41),(19,46),(20,7),(20,37),(21,17),(21,59),(22,1),
  (22,46),(23,23),(23,66),(24,58),(24,70),(25,16),(25,26),(26,7),(26,49),
  (27,11),(27,62),(28,19),(28,22),(29,40),(29,64),(30,1),(30,72),(31,5),
  (31,33),(32,11),(32,74),(33,19),(33,43),(34,29),(35,2),(36,65),(36,70),
  (37,20),(37,54),(38,4),(38,9),(39,72),(40,45),(41,31),(41,55),(42,0),
  (42,63),(43,41),(43,69),(44,2),(44,73),(45,10),(45,34),(46,52),(46,55),
  (47,12),(47,63),(48,25),(48,67),(49,48),(49,58),(50,4),(50,16),(51,8),
  (51,51),(52,28),(52,73),(53,15),(53,57),(54,37),(54,67),(55,28),(55,33),
  (56,8),(56,68),(57,13),(57,21),(58,25),(58,50),(59,53),(59,60),(60,15),
  (60,71),(61,0),(61,57),(62,47),(62,69),(63,27),(63,32),(64,45),(64,71),
  (65,38),(65,68),(66,51),(66,56),(67,20),(67,26),(68,9),(68,18),(69,12),
  (69,31),(70,38),(70,50),(71,10),(71,14),(72,35),(72,44),(73,22),(73,30),
  (74,42),(74,61)]


-- The concrete computations use Lean's compiled decision procedure.
-- The path argument above is a general proof without finite path enumeration.
theorem checked : Safe 75 start ∧ Safe 75 larger ∧ Strong 75 3 start := by
  native_decide

set_option maxRecDepth 4096 in
theorem example_75 :
    Safe 75 start ∧ start.length = 144 ∧
    Safe 75 larger ∧ larger.length = 146 ∧
    ∀ finish : Board, Path 75 142 start finish → finish.length ≤ 144 := by
  obtain ⟨hs,ht,hg⟩ := checked
  refine ⟨hs,rfl,ht,rfl,?_⟩
  exact fun _ path => cannot_grow hg (show 144 < 3 + 142 by decide) path

#print axioms example_75
end NoThree.Example75
