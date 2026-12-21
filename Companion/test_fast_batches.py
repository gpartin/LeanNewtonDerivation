"""Check scheduling invariants only. No model or numerical evolution."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import fast_batches as f


class FastPlan(unittest.TestCase):
    def test_reflection_classes(self):
        for k, count in ((5,172),(6,275)):
            pts = f.columns(k)
            self.assertEqual(len(set(pts)), len(pts))
            self.assertEqual(len(set(map(f.orbit,pts))),count)
            for x,y,z in pts:
                for a,b,c in ((-x,y,z),(x,-z,-y),(-x,-z,-y)):
                    self.assertIn((a,b,c), pts)
                    self.assertEqual(f.orbit((x,y,z)),f.orbit((a,b,c)))

    def test_exact_coverage_mixed_resume(self):
        with TemporaryDirectory() as tmp, patch.object(f.nb, "SOURCE", Path(tmp)):
            for k, size in ((5,6),(6,3)):
                pts = f.columns(k)
                claimed = set()
                def record(a,b,src):
                    self.assertTrue(0 <= a < b <= len(pts))
                    for i in range(a,b):
                        self.assertNotIn(i,claimed)
                        claimed.add(i)
                    path = Path(tmp)/f"Chunk{k}From{a}To{b}.lean"
                    path.write_text(src,encoding='utf8')
                    path.with_suffix(".olean").touch()

                for a,b in [(0,3),(3,6),(len(pts)-2,len(pts))]:
                    record(a,b,f.nb.chunk_source(k,a,b-a))
                def plan_only(name,src):
                    if name.startswith("Quiet") or (Path(tmp)/(name+".lean")).exists():
                        return
                    a,b = map(int,name.split("From")[1].split("To"))
                    _,_,owner,_=f.plan(k)
                    keys = set(map(f.orbit,pts[a:b]))
                    self.assertLessEqual(len(keys - owner.keys()),size)
                    for key in keys & owner.keys():
                        self.assertIn("import ProofParts."+owner[key]+"\n",src)
                    record(a,b,src)
                with patch.object(f.nb,"build",plan_only), patch.object(f.nb,"progress"):
                    f.run(k,size)
                    self.assertEqual(claimed,set(range(len(pts))))
                    f.run(k,size)

    def test_overlapping_ranges_rejected(self):
        with patch.object(f,"existing",return_value=[(0,6,"a"),(4,10,"b")]):
            with self.assertRaises(ValueError):
                f.plan(5)


if __name__ == "__main__":
    unittest.main()
