#pragma once

#include <cstdint>
#include <utility>
#include <vector>

namespace mocha::utils {

/// persistent_vector: A vector that supports checkpointing and backtracking
/// to previous states. Designed for managing constraints at different decision
/// levels in SMT solvers.
///
/// Usage:
///   - Call new_decision_level() when entering a new decision level to save state
///   - Call backtrack(level) to restore the vector to the state at that level
///   - Elements added after a checkpoint will be removed on backtrack
template <typename T>
class persistent_vector {
public:
    using value_type = T;
    using size_type = std::size_t;
    using iterator = typename std::vector<T>::iterator;
    using const_iterator = typename std::vector<T>::const_iterator;

    persistent_vector() = default;

    /// Returns the current decision level (number of checkpoints)
    [[nodiscard]] std::size_t decision_level() const noexcept {
        return checkpoints_.size();
    }
    bool operator==(const persistent_vector<T>& other) const {
        return data_ == other.data_;
    }

    /// Creates a new decision level by recording the current vector size.
    /// Call this when entering a new decision level.
    void new_decision_level() {
        checkpoints_.push_back(data_.size());
    }

    void pop_back(){
        if(!data_.empty()){
            data_.pop_back();
        }
     /// Pops the last decision level, removing all elements added since that checkpoint.
    }
    /// Backtracks to the specified decision level, removing all elements
    /// added after that level's checkpoint.
    /// @param level Target decision level (0 = base level, before any checkpoints)
    void backtrack(std::size_t level) {
        if (level > checkpoints_.size()) {
            return; // Cannot backtrack to a future level
        }

        // Remove checkpoints above target level
        while (checkpoints_.size() > level) {
            std::size_t checkpoint = checkpoints_.back();
            checkpoints_.pop_back();
            // Truncate data to checkpoint size
            if (data_.size() > checkpoint) {
                data_.resize(checkpoint);
            }
        }
    }

    /// Appends an element to the vector
    void push_back(const T& value) {
        data_.push_back(value);
    }

    /// Appends an element to the vector (move version)
    void push_back(T&& value) {
        data_.push_back(std::move(value));
    }

    /// Constructs an element in-place at the end of the vector
    template <typename... Args>
    T& emplace_back(Args&&... args) {
        return data_.emplace_back(std::forward<Args>(args)...);
    }

    /// Returns the number of elements in the vector
    [[nodiscard]] size_type size() const noexcept {
        return data_.size();
    }

    /// Returns true if the vector is empty
    [[nodiscard]] bool empty() const noexcept {
        return data_.empty();
    }

    /// Clears all elements and checkpoints
    void clear() noexcept {
        data_.clear();
        checkpoints_.clear();
    }

    /// Access element at index (no bounds checking)
    [[nodiscard]] T& operator[](size_type index) {
        return data_[index];
    }

    /// Access element at index (no bounds checking) - const version
    [[nodiscard]] const T& operator[](size_type index) const {
        return data_[index];
    }

    /// Access element at index with bounds checking
    [[nodiscard]] T& at(size_type index) {
        return data_.at(index);
    }

    /// Access element at index with bounds checking - const version
    [[nodiscard]] const T& at(size_type index) const {
        return data_.at(index);
    }

    /// Returns reference to the first element
    [[nodiscard]] T& front() {
        return data_.front();
    }

    /// Returns const reference to the first element
    [[nodiscard]] const T& front() const {
        return data_.front();
    }

    /// Returns reference to the last element
    [[nodiscard]] T& back() {
        return data_.back();
    }

    /// Returns const reference to the last element
    [[nodiscard]] const T& back() const {
        return data_.back();
    }

    [[nodiscard]] bool contains(const T& value) const {
        return std::find(data_.begin(), data_.end(), value) != data_.end();
    }

    /// Returns pointer to the underlying data
    [[nodiscard]] T* data() noexcept {
        return data_.data();
    }

    /// Returns const pointer to the underlying data
    [[nodiscard]] const T* data() const noexcept {
        return data_.data();
    }

    /// Returns iterator to the beginning
    [[nodiscard]] iterator begin() noexcept {
        return data_.begin();
    }

    /// Returns const iterator to the beginning
    [[nodiscard]] const_iterator begin() const noexcept {
        return data_.begin();
    }

    /// Returns const iterator to the beginning
    [[nodiscard]] const_iterator cbegin() const noexcept {
        return data_.cbegin();
    }

    /// Returns iterator to the end
    [[nodiscard]] iterator end() noexcept {
        return data_.end();
    }

    /// Returns const iterator to the end
    [[nodiscard]] const_iterator end() const noexcept {
        return data_.end();
    }

    /// Returns const iterator to the end
    [[nodiscard]] const_iterator cend() const noexcept {
        return data_.cend();
    }

    /// Reserves memory for n elements
    void reserve(size_type n) {
        data_.reserve(n);
    }

    std::vector<T>& vector() noexcept {
        return data_;
    }

    /// Returns the capacity of the underlying vector
    [[nodiscard]] size_type capacity() const noexcept {
        return data_.capacity();
    }

private:
    std::vector<T> data_;                   ///< The actual data storage
    std::vector<size_type> checkpoints_;    ///< Stack of sizes at each decision level
};

} // namespace mocha::utils