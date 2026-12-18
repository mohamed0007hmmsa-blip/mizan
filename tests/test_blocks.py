"""Tests for engine.blocks: Block / Drawing invariants."""

import unittest

from engine.blocks import Block, Drawing, is_valid_token, neighbours4


class TestTokens(unittest.TestCase):
    def test_valid_tokens(self):
        for tok in ("*", "#", "+", "-", "A", "red", "blue"):
            self.assertTrue(is_valid_token(tok), tok)

    def test_invalid_tokens(self):
        for tok in ("", "a b", "x,y", "a=b", "a|b"):
            self.assertFalse(is_valid_token(tok), tok)


class TestBlock(unittest.TestCase):
    def test_position_and_key(self):
        b = Block(2, 3, "red", "#")
        self.assertEqual(b.position, (2, 3))
        self.assertEqual(b.key, (2, 3, "red", "#"))

    def test_dict_round_trip(self):
        b = Block(1, 0, "blue", "+")
        self.assertEqual(Block.from_dict(b.to_dict()), b)


class TestDrawing(unittest.TestCase):
    def test_empty(self):
        d = Drawing.empty(3, 2)
        self.assertEqual((d.width, d.height), (3, 2))
        self.assertEqual(d.n_filled, 0)
        self.assertIsNone(d.at(0, 0))

    def test_from_cells_and_at(self):
        d = Drawing.from_cells(3, 3, [Block(1, 1, "red", "#")])
        self.assertEqual(d.n_filled, 1)
        self.assertEqual(d.at(1, 1), Block(1, 1, "red", "#"))
        self.assertIsNone(d.at(0, 0))

    def test_from_cells_rejects_outside(self):
        with self.assertRaises(ValueError):
            Drawing.from_cells(2, 2, [Block(2, 0, "red", "#")])

    def test_from_cells_rejects_duplicate(self):
        with self.assertRaises(ValueError):
            Drawing.from_cells(2, 2, [Block(0, 0, "red", "#"),
                                       Block(0, 0, "blue", "*")])

    def test_at_rejects_outside(self):
        d = Drawing.empty(2, 2)
        with self.assertRaises(ValueError):
            d.at(2, 0)

    def test_counts_and_used(self):
        d = Drawing.from_cells(3, 3, [
            Block(0, 0, "red", "#"), Block(1, 0, "red", "*"),
            Block(2, 2, "blue", "#")])
        self.assertEqual(d.count_by_color("red"), 2)
        self.assertEqual(d.count_by_color("blue"), 1)
        self.assertEqual(d.count_by_symbol("#"), 2)
        self.assertEqual(d.colors_used(), ("blue", "red"))
        self.assertEqual(d.symbols_used(), ("#", "*"))

    def test_filled_cells_row_major(self):
        d = Drawing.from_cells(3, 3, [
            Block(2, 2, "red", "#"), Block(0, 0, "blue", "*"),
            Block(1, 0, "red", "#")])
        self.assertEqual([(b.x, b.y) for b in d.filled_cells()],
                         [(0, 0), (1, 0), (2, 2)])

    def test_symmetry(self):
        # Vertically symmetric (left-right pairs) but NOT
        # horizontally symmetric: the top-row pair has no
        # bottom-row mirror. (A drawing with blocks only in the
        # middle row would be symmetric on both axes, since the
        # middle row maps to itself.)
        sym = Drawing.from_cells(3, 3, [
            Block(0, 0, "red", "#"), Block(2, 0, "red", "#"),
            Block(0, 1, "red", "#"), Block(2, 1, "red", "#"),
            Block(1, 1, "blue", "+")])
        self.assertTrue(sym.is_symmetric("vertical"))
        self.assertFalse(sym.is_symmetric("horizontal"))
        self.assertFalse(sym.is_symmetric("both"))

    def test_rows_as_text(self):
        d = Drawing.from_cells(2, 2, [Block(0, 0, "red", "#")])
        rows = d.rows_as_text()
        self.assertEqual(rows[0], "red=#,.")
        self.assertEqual(rows[1], ".,.")

    def test_dict_round_trip(self):
        d = Drawing.from_cells(3, 3, [Block(0, 0, "red", "#"),
                                       Block(2, 2, "blue", "*")])
        self.assertEqual(Drawing.from_dict(d.to_dict()), d)

    def test_equality(self):
        a = Drawing.from_cells(2, 2, [Block(0, 0, "red", "#")])
        b = Drawing.from_cells(2, 2, [Block(0, 0, "red", "#")])
        c = Drawing.from_cells(2, 2, [Block(0, 0, "blue", "#")])
        self.assertEqual(a, b)
        self.assertNotEqual(a, c)


class TestNeighbours(unittest.TestCase):
    def test_neighbours4(self):
        self.assertEqual(set(neighbours4(1, 1)),
                         {(0, 1), (2, 1), (1, 0), (1, 2)})


if __name__ == "__main__":
    unittest.main()
